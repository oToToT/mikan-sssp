#include "solver_internal.hpp"
#include "reference/cycle.hpp"
#include "reference/scaling.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <functional>
#include <limits>
#include <map>
#include <numeric>
#include <optional>
#include <queue>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <vector>

namespace mikan {
using namespace detail;

#ifdef MIKAN_TESTING
namespace detail {
void verify_stages_for_testing() {
  SolverStats stats;
  // Cliques separated by expensive arcs supply compact pieces of several
  // sizes. The price perturbation preserves a mean cycle cost of at least one.
  for (V clusters : {1, 3, 8, 32}) {
    const V width = 16, n = width * clusters;
    DirectedGraph input(n);
    for (V g = 0; g < clusters; ++g) {
      V start = g * width;
      for (V u = 0; u < width; ++u)
        for (V v = 0; v < width; ++v)
          if (u != v) input.add_edge(start + u, start + v, 1 + Weight(v % 4) - Weight(u % 4));
      input.add_edge(start, (start + width) % n, 4 * n);
    }
    Graph graph(input, 0);
    for (unsigned cutoff : {2, 4, 8})
      Scaling(graph, stats, cutoff, Constructor::staged).check_stages_for_testing();
  }
  DirectedGraph path(256);
  for (V v = 1; v < path.vertex_count(); ++v) path.add_edge(v - 1, v, 1);
  path.add_edge(path.vertex_count() - 1, 0, 1);
  Graph path_graph(path, 0);
  Scaling(path_graph, stats, 0, Constructor::adaptive).check_stages_for_testing(true);
  if (!stats.staged_fallbacks) throw std::runtime_error("short-shell exhaustion missed the fallback");
  if (!stats.staged_frontiers || !stats.staged_restarts || !stats.staged_heavy)
    throw std::runtime_error("staged fixtures missed a constructor outcome");
}

void verify_band_for_testing() {
  SolverStats stats;
  // The clique fixtures of the staged check: heavy pieces and light cliques
  // separated by expensive arcs, at the real parameters (bands of width zero).
  for (V clusters : {1, 3, 8, 32}) {
    const V width = 16, n = width * clusters;
    DirectedGraph input(n);
    for (V g = 0; g < clusters; ++g) {
      V start = g * width;
      for (V u = 0; u < width; ++u)
        for (V v = 0; v < width; ++v)
          if (u != v) input.add_edge(start + u, start + v, 1 + Weight(v % 4) - Weight(u % 4));
      input.add_edge(start, (start + width) % n, 4 * n);
    }
    Graph graph(input, 0);
    Scaling(graph, stats).check_band_for_testing();
  }
  if (!stats.band_light || !stats.band_heavy || !stats.band_outer_merges)
    throw std::runtime_error("band fixtures missed a split outcome");
  // Bidirectional paths with costs in [1, 16] perturbed by prices in {0, 1, 2}:
  // every cycle stays positive and costs stay at least -2. With the actual
  // bit length for L and wide bands G >= 24L the root bands have positive
  // width, so the inner merge on their union runs.
  for (V n : {2048, 4096}) {
    DirectedGraph input(n);
    std::uint64_t state = n;
    const auto next = [&] {
      state = state * 6364136223846793005ULL + 1442695040888963407ULL;
      return static_cast<Weight>(state >> 33);
    };
    std::vector<Weight> price(n);
    for (auto &p : price) p = next() % 3;
    for (V v = 1; v < n; ++v) {
      input.add_edge(v - 1, v, 1 + next() % 16 + price[v - 1] - price[v]);
      input.add_edge(v, v - 1, 1 + next() % 16 + price[v] - price[v - 1]);
    }
    for (V i = 0; i < n; ++i) {
      const V u = static_cast<V>(next()) % n, v = (u + 1 + static_cast<V>(next()) % 8) % n;
      input.add_edge(u, v, 1 + 4 * ((u > v ? u - v : v - u) + next() % 4) + price[u] - price[v]);
    }
    Graph graph(input, 0);
    const auto before = stats.band_inner_merges;
    for (std::size_t width : {std::size_t{1}, std::size_t{2}}) {
      Scaling instance(graph, stats);
      const std::size_t L = std::max(1U, bits(n + 2 * graph.edges.size() - 1));
      instance.shrink_band_parameters_for_testing(24 * L * width);
      if (!instance.band_width_for_testing(4 * n))
        throw std::runtime_error("band fixture has zero root width");
      instance.check_band_for_testing();
    }
    if (stats.band_inner_merges == before)
      throw std::runtime_error("wide bands missed the inner merge");
  }
}

// Inputs for the deep split. An edge costs max(-2, c + p(u) - p(v)) with
// c >= 1, so every cycle costs at least its length and every edge at least
// -2. Prices that fall steadily along the vertex order give long negative
// walks, and random prices give walks that turn often.
static DirectedGraph deep_fixture(int shape, int prices, V n, std::uint64_t seed) {
  DirectedGraph input(n);
  std::uint64_t state = seed * 0x9E3779B97F4A7C15ULL + n + 16 * shape + prices;
  const auto next = [&] {
    state = state * 6364136223846793005ULL + 1442695040888963407ULL;
    return static_cast<Weight>(state >> 33);
  };
  std::vector<Weight> price(n);
  for (V v = 0; v < n; ++v) {
    if (prices == 0) price[v] = next() % 3;
    else if (prices == 1) price[v] = (v ? price[v - 1] : 0) - next() % 4;
    else if (prices == 2) price[v] = (v ? price[v - 1] : 0) + (next() % 8 < 5 ? -3 : 9) * (next() % 2);
    else price[v] = next() % (prices == 3 ? 24 : static_cast<Weight>(n));
  }
  const auto edge = [&](V u, V v, Weight c) {
    input.add_edge(u, v, std::max<Weight>(-2, c + price[u] - price[v]));
  };
  if (shape == 0) {
    // A two-way path with chords: balls grow slowly, so cuts are light at every level.
    for (V v = 1; v < n; ++v) {
      edge(v - 1, v, 1 + next() % 4);
      edge(v, v - 1, 1 + next() % 4);
    }
    for (V i = 0; i < n; ++i) {
      const V u = static_cast<V>(next()) % n, v = (u + 1 + static_cast<V>(next()) % 8) % n;
      edge(u, v, 1 + 2 * ((u > v ? u - v : v - u) + next() % 4));
    }
  } else if (shape == 1) {
    // Cliques of several sizes along a two-way path: compact pieces above the limit.
    V v = 0;
    for (V size = 2; v < n; size = 2 + (size * 5 + 3) % 23) {
      const V end = std::min(n, v + size);
      for (V a = v; a < end; ++a)
        for (V b = v; b < end; ++b)
          if (a != b) edge(a, b, 1 + next() % 3);
      if (end < n) {
        edge(end - 1, end, 1 + next() % 40);
        edge(end, end - 1, 1 + next() % 40);
      }
      v = end;
    }
  } else if (shape == 2) {
    // One dense block in the middle of a two-way path.
    const V size = std::max<V>(4, static_cast<V>(bits(n)) * 3), start = n / 2 - size / 2;
    for (V v = 1; v < n; ++v) {
      edge(v - 1, v, 1 + next() % 16);
      edge(v, v - 1, 1 + next() % 16);
    }
    for (V a = start; a < start + size; ++a)
      for (V b = start; b < start + size; ++b)
        if (a != b && (a + b) % 2) edge(a, b, 1 + next() % 2);
  } else if (shape == 4) {
    // Hubs on a two-way path of long edges. A source hub reaches every third
    // vertex cheaply and is hard to reach, and a sink hub is the reverse. So
    // around a source hub only the inward ball is small, and around a sink
    // hub only the outward ball.
    for (V v = 1; v < n; ++v) {
      edge(v - 1, v, 16 + next() % 16);
      edge(v, v - 1, 16 + next() % 16);
    }
    const V size = 6;
    for (V hub = 0; hub < 4; ++hub) {
      const V start = n * (hub < 2 ? 6 + hub : 12 + hub) / 20;
      for (V a = start; a < start + size; ++a)
        for (V b = start; b < start + size; ++b)
          if (a != b) edge(a, b, 1 + next() % 2);
      for (V v = hub; v < n; v += 3) {
        if (v >= start && v < start + size) continue;
        for (V a = start; a < start + 2; ++a)
          hub < 2 ? edge(a, v, 1 + next() % 2) : edge(v, a, 1 + next() % 2);
      }
    }
  } else if (shape == 5) {
    // Ten dense blocks, each a tenth of the mass, that only cheap one-way
    // edges join. A block is a compact piece, so each one becomes a stored
    // center, and its ball holds every block that it reaches or that reaches
    // it. Blocks 0 and 1 both reach block 2 and are cut outward. Blocks 4
    // and 5 are both reached from block 3, and they reach blocks 6 and 7, so
    // their outward balls are too heavy and they are cut inward. Two balls of
    // the same direction then share a block, the later cut gets only what the
    // earlier one left, and cheap edges join the two cores. So the order of
    // two cuts of the same direction matters.
    const V size = n / 10;
    const auto link = [&](V from, V to) {
      for (V i = 0; i < 3; ++i) edge(from * size + 1 + i, to * size + 1 + 2 * i, 1);
    };
    for (V block = 0; block < 10; ++block) {
      const V start = block * size, end = block == 9 ? n : start + size;
      for (V v = start; v < end; ++v) {
        edge(v, v + 1 < end ? v + 1 : start, 1);
        for (int i = 0; i < 8; ++i)
          edge(v, start + static_cast<V>(next()) % (end - start), 1 + next() % 2);
      }
      if (block) edge(0, start, 2 * static_cast<Weight>(n));
    }
    for (V source : {0, 1}) link(source, 2);
    for (V middle : {4, 5}) {
      link(3, middle);
      link(middle, 6);
      link(middle, 7);
    }
  } else if (shape == 6) {
    // Five dense blocks with most of the mass, each with a long two-way tail
    // of spaced vertices. The blocks are compact pieces, so a batch cuts wide
    // around each of them, and the tail fills both peels of that cut.
    const V size = n / 10;
    for (V block = 0; block < 5; ++block) {
      const V start = block * size, tail = 5 * size + block * size;
      for (V v = start; v < start + size; ++v) {
        edge(v, v + 1 < start + size ? v + 1 : start, 1);
        for (int i = 0; i < 8; ++i)
          edge(v, start + static_cast<V>(next()) % size, 1 + next() % 2);
      }
      if (block) edge(0, start, 2 * static_cast<Weight>(n));
      const V end = block == 4 ? n : tail + size;
      for (V v = tail; v < end; ++v) {
        const V before = v == tail ? start : v - 1;
        edge(before, v, 4 + next() % 8);
        edge(v, before, 4 + next() % 8);
      }
    }
  } else {
    // Hops on a ring whose costs grow with their length, with short cycles.
    for (V i = 0; i < 3 * n; ++i) {
      const V u = static_cast<V>(next()) % n;
      const V hop = 1 + static_cast<V>(next()) % (1 + static_cast<V>(next()) % 64);
      edge(u, (u + hop) % n, 1 + static_cast<Weight>(hop) * (1 + next() % 3));
      if (next() % 4 == 0) edge((u + hop) % n, u, 1 + next() % 8);
    }
    for (V v = 0; v < n; ++v) edge(v, (v + 1) % n, 1 + next() % 32);
  }
  return input;
}

// Appendix A runs one complete correction, including its two trial
// passes. The path edges come first to fix the DFS and center orders.
static void verify_call_example_for_testing() {
  constexpr V n = 448;
  DirectedGraph input(n);
  for (V v = 1; v < n; ++v) input.add_edge(v - 1, v, 8);
  input.add_edge(1, 0, -2);
  input.add_edge(2, 1, -2);
  input.add_edge(4, 3, -2);
  input.add_edge(0, 3, 2);
  input.add_edge(0, 4, 2);
  Graph graph(input, 0);
  SolverStats s;
  Scaling instance(graph, s, 0, Constructor::aligned);
  instance.coarse_batch_parameters_for_testing();
  const auto answer = instance.trial_for_testing(graph.order, 4 * n);
  Labels expected(n, 0);
  expected[0] = expected[3] = -4;
  expected[1] = expected[4] = -2;
  if (answer != expected || s.batch_divisions != 1 || s.batch_tolerated ||
      s.batch_retries || s.batch_wide_cuts || s.batch_heavy || s.band_heavy ||
      s.band_light != 10 || s.deep_levels != 10 || s.recursion_calls != 426 ||
      s.max_recursion_depth != 1 || s.ordered_merges != 2 ||
      s.band_inner_merges != 1 || s.band_inner_rounds != 1 ||
      s.band_outer_merges != 1 || s.band_outer_rounds != 2)
    throw std::runtime_error("the correction trace in Appendix A has changed");
}

void verify_deep_for_testing() {
  verify_call_example_for_testing();
  SolverStats stats, batch_stats, coarse;
  // The clique fixtures of the staged check at the real parameters, where
  // bands have width zero: restarts, wide cuts and the heavy outcome.
  for (V clusters : {1, 3, 8, 32}) {
    const V width = 16, n = width * clusters;
    DirectedGraph input(n);
    for (V g = 0; g < clusters; ++g) {
      V start = g * width;
      for (V u = 0; u < width; ++u)
        for (V v = 0; v < width; ++v)
          if (u != v) input.add_edge(start + u, start + v, 1 + Weight(v % 4) - Weight(u % 4));
      input.add_edge(start, (start + width) % n, 4 * n);
    }
    Graph graph(input, 0);
    for (unsigned gained : {2, 4})
      Scaling(graph, stats, gained, Constructor::deep).check_multilevel_for_testing();
    Scaling(graph, batch_stats, 0, Constructor::batch).check_multilevel_for_testing();
  }
  if (!stats.deep_frontiers || !stats.deep_restarts || !stats.deep_heavy || !stats.deep_wide_cuts)
    throw std::runtime_error("deep fixtures missed a constructor outcome");
  // Force the split even when the preliminary trial could finish early.
  // An 85-cycle has mass 255. A path on 86 vertices has mass 256.
  for (V n : {17, 43, 85, 86}) {
    DirectedGraph input(n);
    for (V v = 1; v < n; ++v) input.add_edge(v - 1, v, v % 3 ? -2 : 7);
    if (n != 86) input.add_edge(n - 1, 0, 7);
    Graph graph(input, 0);
    for (auto mode : {Constructor::batch, Constructor::aligned}) {
      SolverStats local;
      Scaling(graph, local, 0, mode).check_multilevel_for_testing();
      if (!local.deep_levels || (local.batch_divisions == 0) != (n < 86) ||
          (n < 86 && local.deep_levels > 8))
        throw std::runtime_error("batch division at the small-region threshold");
    }
  }
  // Shells and bands of positive width: the actual bit length for L with a
  // wide band, and coarse grids. One call on restricted costs at a time.
  SolverStats wide, aligned_stats;
  for (int shape = 0; shape < 7; ++shape)
    for (int prices = 0; prices < 5; ++prices)
      for (V n : {600, 1500, 4000}) {
        const auto input = deep_fixture(shape, prices, n, 1 + n % 7);
        Graph graph(input, 0);
        const std::size_t L = std::max(1U, bits(graph.order.size() + 2 * graph.edges.size() - 1));
        Scaling(graph, batch_stats, 0, Constructor::batch).check_multilevel_for_testing();
        Scaling batched(graph, coarse, 0, Constructor::batch);
        batched.coarse_batch_parameters_for_testing();
        batched.check_multilevel_for_testing();
        Scaling aligned(graph, aligned_stats, 0, Constructor::aligned);
        aligned.coarse_batch_parameters_for_testing();
        aligned.check_multilevel_for_testing();
        for (int grid = 0; grid < 4 && shape < 6; ++grid)
          for (unsigned gained : {2, 4, 8}) {
            Scaling instance(graph, wide, gained, Constructor::deep);
            if (grid == 0) instance.shrink_deep_parameters_for_testing(24 * L, gained);
            if (grid == 1) instance.coarse_deep_parameters_for_testing(1, 2, 2, gained);
            if (grid == 2) instance.coarse_deep_parameters_for_testing(2, 4, 3, gained);
            if (grid == 3) instance.coarse_deep_parameters_for_testing(3, 3, 1, gained);
            instance.check_multilevel_for_testing();
          }
      }
  if (!wide.deep_frontiers || !wide.deep_restarts || !wide.deep_heavy)
    throw std::runtime_error("wide deep fixtures missed a constructor outcome");
  if (wide.deep_band_levels <= 10 || !wide.deep_wide_bands)
    throw std::runtime_error("deep fixtures missed deeply nested bands or the band of a wide cut");
  if (!wide.deep_out_chains || !wide.deep_in_chains)
    throw std::runtime_error("deep fixtures missed two wide cuts of one direction");
  if (wide.band_inner_rounds < 3 || wide.band_outer_rounds < 3 || !wide.deep_checked_merges)
    throw std::runtime_error("deep fixtures did not exercise the merge rounds");
  if (!batch_stats.batch_heavy || !batch_stats.batch_retries || !batch_stats.batch_wide_cuts ||
      !batch_stats.batch_tolerated)
    throw std::runtime_error("batched fixtures missed a constructor outcome");
  if (!coarse.deep_checked_merges || !coarse.deep_wide_bands || !coarse.deep_band_levels)
    throw std::runtime_error("batched fixtures missed a positive-width merge");
  if (!batch_stats.batch_skipped && !coarse.batch_skipped)
    throw std::runtime_error("batched fixtures never skipped a depleted seed set");
  if (!aligned_stats.batch_heavy || !aligned_stats.batch_wide_cuts || !aligned_stats.batch_retries ||
      !aligned_stats.batch_middle_merges || !aligned_stats.batch_nested_peels ||
      !aligned_stats.deep_checked_merges)
    throw std::runtime_error("aligned fixtures missed a heavy ending, a retry or a nested merge");
  if (!coarse.batch_middle_merges || !coarse.batch_nested_peels)
    throw std::runtime_error("batched fixtures missed the merge between the two wide peels");
  {
    // The choice of a cut of three widths, on records made up for the purpose.
    DirectedGraph input(48);
    for (V v = 1; v < 48; ++v) input.add_edge(v - 1, v, 1);
    Graph graph(input, 0);
    SolverStats unused;
    if (Scaling(graph, unused, 0, Constructor::batch).check_triple_cut_for_testing(7) < 100)
      throw std::runtime_error("wide cut fixtures rarely rejected the first index");
  }
  {
    DirectedGraph input(64);
    input.add_edge(0, 1, 3);
    input.add_edge(1, 2, 3);
    input.add_edge(1, 3, 3);
    input.add_edge(2, 4, 0);
    input.add_edge(3, 4, 0);
    for (V v = 4; v < 64; ++v) input.add_edge(v, v + 1 < 64 ? v + 1 : 4, 0);
    Graph graph(input, 0);
    SolverStats unused;
    Scaling(graph, unused, 0, Constructor::aligned).check_shared_heavy_for_testing();
  }
  // Whole solves through every scaling round, against Bellman-Ford.
  std::uint64_t state = 99;
  const auto next = [&] {
    state = state * 6364136223846793005ULL + 1442695040888963407ULL;
    return static_cast<Weight>(state >> 33);
  };
  for (int trial = 0; trial < 60; ++trial) {
    const V n = 200 + static_cast<V>(next()) % 1800;
    DirectedGraph input(n);
    std::vector<Weight> price(n);
    for (auto &p : price) p = next() % 100000 - 50000;
    for (V v = 1; v < n; ++v) {
      const V u = trial % 2 ? v - 1 : static_cast<V>(next()) % v;
      input.add_edge(u, v, price[v] - price[u] + next() % 50);
      if (next() % 3) input.add_edge(v, u, price[u] - price[v] + next() % 50);
    }
    for (V i = 0; i < 2 * n; ++i) {
      const V u = static_cast<V>(next()) % n, v = static_cast<V>(next()) % n;
      input.add_edge(u, v, price[v] - price[u] + next() % 400);
    }
    if (trial % 10 == 9) {
      const auto e = input.edge(static_cast<EdgeId>(next()) % input.edge_count());
      input.add_edge(e.to, e.from, -e.weight - 1);
    }
    const auto oracle = bellman_ford(input, 0);
    Graph graph(input, 0);
    const std::size_t L = std::max(1U, bits(graph.order.size() + 2 * graph.edges.size() - 1));
    for (int grid = 0; grid < 7; ++grid) {
      const unsigned gained = 2 << (trial % 3);
      Scaling instance(graph, grid < 3 ? wide : grid == 3 ? batch_stats : coarse,
                       grid < 3 ? gained : 0, grid < 3 ? Constructor::deep :
                       grid < 5 ? Constructor::batch : Constructor::aligned);
      if (grid == 4 || grid == 6) instance.coarse_batch_parameters_for_testing();
      if (grid == 0) instance.shrink_deep_parameters_for_testing(24 * L, gained);
      if (grid == 1) instance.coarse_deep_parameters_for_testing(1, 2, 2, gained);
      if (grid == 2) instance.coarse_deep_parameters_for_testing(2, 4, 3, gained);
      std::vector<Wide> values;
      bool cycle = false;
      try {
        values = instance.solve();
      } catch (const NegativeCycle &) {
        cycle = true;
      }
      if (cycle != (oracle.status == SsspStatus::reachable_negative_cycle))
        throw std::runtime_error("multilevel solve disagrees with Bellman-Ford on the cycle");
      if (cycle) continue;
      for (auto [original, compact] : graph.ids)
        if (narrow_distance(values[compact]) != oracle.distance[original].value)
          throw std::runtime_error("multilevel solve disagrees with Bellman-Ford on a distance");
    }
  }
}

void verify_residue_scaling_for_testing() {
  // Check the native word boundary and residues that span all 64 low bits.
  constexpr Wide half = Wide{1} << 126;
  constexpr Wide maximum = half + (half - 1);
  constexpr Wide minimum = -maximum - 1;
  if (scale_up(INT64_MIN, 64) != minimum ||
      floor_shift(maximum, wide_sign_bit + 1) != 0 ||
      floor_shift(minimum, wide_sign_bit + 1) != -1)
    throw std::runtime_error("signed 128-bit scaling boundary");

  const auto expect_range_error = [](auto operation) {
    try {
      (void)operation();
    } catch (const std::range_error &) {
      return;
    }
    throw std::runtime_error("signed 128-bit intermediate overflow was accepted");
  };
  expect_range_error([&] { return add_wide(maximum, 1); });
  expect_range_error([&] { return subtract_wide(minimum, 1); });
  expect_range_error([] { return scale_up(INT64_MIN, 65); });
  expect_range_error([&] { return round_down_residue(minimum, 1, 1); });

  for (unsigned h : {0U, 1U, 31U, 63U, 64U}) {
    const auto mask = h == 64 ? UINT64_MAX : (UINT64_C(1) << h) - 1;
    for (auto r : {UINT64_C(0), UINT64_C(1), UINT64_MAX}) {
      const Wide low = r & mask;
      for (Wide q : {scale_up(INT64_MIN, 3), Wide{-1}, Wide{0}, scale_up(INT64_MAX, 3)}) {
        const Wide expected = add_wide(scale_up(floor_shift(subtract_wide(q, low), h), h), low);
        if (round_down_residue(q, r, mask) != expected)
          throw std::runtime_error("incorrect unsigned residue subtraction");
      }
    }
  }
  const V n = 65;
  const unsigned full = bits(n) + 1;
  for (unsigned h : {0U, 1U, 3U, full}) {
    DirectedGraph input(n);
    for (V v = 1; v < n; ++v) {
      input.add_edge(v - 1, v, -1);
      input.add_edge(v, v - 1, 1);
    }
    const Weight gap = Weight{1} << h;
    input.add_edge(n - 1, n - 1, gap);
    SolverStats stats;
    Graph graph(input, 0);
    auto answer = Scaling(graph, stats).solve();
    const unsigned shift = full - h;
    if (stats.saved_scale_bits != h || stats.integer_scales != (shift <= 1 ? 0 : shift + 1))
      throw std::runtime_error("residue certificate used the wrong number of scales");
    for (auto [v, i] : graph.ids)
      if (narrow_distance(answer[i]) != -static_cast<Weight>(v))
        throw std::runtime_error("incorrect signed residue rounding");
    input.add_edge(n - 1, n - 1, -gap);
    Graph cyclic(input, 0);
    try {
      Scaling(cyclic, stats).solve();
    } catch (const NegativeCycle &) {
      continue;
    }
    throw std::runtime_error("residue scaling masked a negative cycle");
  }
}

void verify_cycle_reconstruction_for_testing() {
  // The failed set is acyclic. Its weak diameter is one via vertex 0,
  // which is not in the set. All chain edges ascend in the singleton cover.
  constexpr V n = 18;
  DirectedGraph input(n);
  for (V v = 1; v < n; ++v) {
    input.add_edge(0, v, 0);
    input.add_edge(v, 0, 1);
    if (v + 1 < n) input.add_edge(v, v + 1, -1);
  }
  Graph graph(input, 0);
  SolverStats stats;
  Scaling instance(graph, stats, 0, Constructor::aligned);
  Vertices vertices;
  std::vector<Solved> singletons;
  for (V v = 1; v < n; ++v) {
    vertices.push_back(graph.ids.at(v));
    singletons.push_back({{graph.ids.at(v)}, {0}});
  }
  std::reverse(vertices.begin(), vertices.end());
  for (bool trial : {false, true}) {
    try {
      if (trial) instance.trial_for_testing(vertices, 1);
      else instance.merge_for_testing(vertices, singletons, 2);
      throw std::runtime_error("expected an exhausted correction");
    } catch (const NegativeCycle &failure) {
      V x = 0;
      Weight total = 0;
      for (auto id : failure.witness.cycle) {
        const auto &e = input.edge(id);
        if (e.from != x) throw std::runtime_error("return walk is disconnected");
        total += e.weight;
        x = e.to;
      }
      if (x != 0 || total >= 0 || !failure.witness.path.empty())
        throw std::runtime_error("missing negative cycle through the outside vertex");
    }
  }

  // The first simple cycle of this walk is nonnegative. Erasing it
  // leaves the negative cycle 0 -> 1 -> 2 -> 3 -> 0.
  DirectedGraph overlap(5);
  overlap.add_edge(0, 1, 0);
  overlap.add_edge(1, 2, -1);
  overlap.add_edge(2, 3, -1);
  overlap.add_edge(3, 4, 1);
  overlap.add_edge(4, 3, 0);
  overlap.add_edge(3, 0, 0);
  Graph compact(overlap, 0);
  Labels costs;
  for (const auto &e : compact.edges) costs.push_back(e.weight);
  Vertices walk{1, 2, 3, 4};
  close_path(compact, costs, stats, walk);
  const auto witness = connect_cycle(compact, stats, extract_cycle(compact, stats, walk));
  if (witness.cycle != std::vector<EdgeId>{0, 1, 2, 5})
    throw std::runtime_error("nonnegative loop was not erased");
}

void verify_integer_overlap_for_testing() {
  DirectedGraph input(5);
  for (V i = 0; i < 4; ++i) input.add_edge(i, i + 1, -2);
  Graph graph(input, 0);
  SolverStats stats;
  Scaling instance(graph, stats);
  // At vertex 1 choosing the lowest possible color strands the path before
  // vertex 2. Its four edges have to fit into a single descending segment.
  std::vector<Solved> children{{{1, 3, 4}, {0, 0, -2}}, {{1, 2, 3}, {0, -2, -4}},
                               {{0, 1, 3}, {0, -2, 0}}};
  if (instance.merge_for_testing(graph.order, children) != Labels{0, -2, -4, -6, -8})
    throw std::runtime_error("overlapping copy graph failed to recover a descending path");
}
} // namespace detail
#endif

// The budget of the FIFO scan: 4m edge examinations.
static std::uint64_t queue_budget(const DirectedGraph &graph) {
  const std::uint64_t m = graph.edge_count();
  return m > std::numeric_limits<std::uint64_t>::max() / 4 ? std::numeric_limits<std::uint64_t>::max()
                                                           : 4 * m;
}

// The public entries skip both scans on the input edge list when the graph has
// more vertex IDs than edges plus one (alternating_distances), since dense
// labels would cost more than the edges. They pass this test to run the FIFO
// scan on the reachable part instead.
static bool skipped_input_scans(const SolverStats &stats) { return stats.alternating_passes == 0; }

static SparseSolverResult compact_distances(const DirectedGraph &input, Vertex source,
                                            SolverStats initial_stats, unsigned cutoff = 0,
                                            Constructor constructor = Constructor::batch,
                                            bool try_ordered = true, bool try_queue = false) {
  if (source >= input.vertex_count()) {
    throw std::out_of_range("source vertex is outside the graph");
  }
  static_assert(sizeof(V) <= sizeof(std::uint64_t), "indices must fit in 64 bits");
  Graph graph(input, source);
  SparseSolverResult result;
  result.stats = initial_stats;
  auto &stats = result.stats;
  stats.peak_vertices = std::max(stats.peak_vertices, graph.ids.size());
  stats.peak_edges = std::max(stats.peak_edges, graph.edges.size());
  auto values = try_ordered ? graph.ordered_distances(stats) : std::nullopt;
  stats.ordered_scan_solved = values.has_value();
  if (!values && try_queue) values = graph.queue_distances(queue_budget(input), stats);
  if (!values) {
    try {
      values = Scaling(graph, stats, cutoff, constructor).solve();
    } catch (NegativeCycle &failure) {
      result.sssp.status = SsspStatus::reachable_negative_cycle;
      result.witness = std::move(failure.witness);
      return result;
    }
  }
  result.sssp.distance.reserve(graph.ids.size());
  for (auto [original, compact] : graph.ids)
    result.sssp.distance.push_back({original, narrow_distance((*values)[compact])});
  return result;
}

// A label always witnesses a source walk. Once the queue drains, every
// outgoing row has been checked since its tail's last improvement.
static std::optional<std::vector<DistanceLabel>>
queue_certificate(const DirectedGraph &graph, Vertex source, SolverStats &stats) {
  // The input-order passes stopped early. Either they never ran, and the scan
  // runs after compaction (skipped_input_scans), or a walk overflowed 64 bits,
  // and the full solver decides.
  if (stats.alternating_passes != 3) return std::nullopt;
  auto remaining = queue_budget(graph);
  std::vector<DistanceLabel> labels(graph.vertex_count());
  std::vector<bool> queued(labels.size());
  std::deque<Vertex> queue{source};
  labels[source] = {DistanceKind::finite, 0};
  queued[source] = true;
  try {
    while (!queue.empty()) {
      auto u = queue.front();
      queue.pop_front();
      queued[u] = false;
      auto row = graph.outgoing_edges(u);
      if (row.size() > remaining) return std::nullopt;
      remaining -= row.size();
      for (auto id : row) {
        ++stats.edge_scans;
        const auto &edge = graph.edge(id);
        auto next = checked_weight_add(labels[u].value, edge.weight);
        auto &head = labels[edge.to];
        if (head.kind == DistanceKind::finite && head.value <= next) continue;
        head = {DistanceKind::finite, next};
        if (!queued[edge.to]) {
          queue.push_back(edge.to);
          queued[edge.to] = true;
        }
      }
    }
  } catch (const std::overflow_error &) {
    return std::nullopt;
  }
  stats.queue_scan_solved = true;
  return labels;
}

static SparseSolverResult
sparse_solver(const DirectedGraph &input, Vertex source, unsigned cutoff, bool repair,
              Constructor constructor = Constructor::batch) {
  SparseSolverResult result;
  auto labels = detail::alternating_distances(input, source, result.stats);
  if (!labels && repair) labels = queue_certificate(input, source, result.stats);
  if (labels) {
    const auto reached = std::count_if(labels->begin(), labels->end(), [](const DistanceLabel &label) {
      return label.kind == DistanceKind::finite;
    });
    result.sssp.distance.reserve(reached);
    for (V v = 0; v < labels->size(); ++v) {
      if ((*labels)[v].kind == DistanceKind::finite)
        result.sssp.distance.push_back({v, (*labels)[v].value});
    }
    return result;
  }
  return compact_distances(input, source, result.stats, cutoff, constructor, true,
                           repair && skipped_input_scans(result.stats));
}

SparseSolverResult
reference::shortest_paths_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 0, true);
}

SparseSolverResult
reference::aligned_shortest_paths_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 0, true, Constructor::aligned);
}

SparseSolverResult
detail::staged_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 4, false, Constructor::staged);
}

SparseSolverResult
detail::local_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 0, false, Constructor::adaptive);
}

SparseSolverResult
detail::band_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 0, false, Constructor::band);
}

SparseSolverResult
detail::deep_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 2, false, Constructor::deep);
}

static SolverResult expand_result(const DirectedGraph &graph, SparseSolverResult sparse) {
  SolverResult output;
  output.stats = sparse.stats;
  output.stats.peak_vertices =
      std::max(output.stats.peak_vertices, graph.vertex_count());
  output.stats.peak_edges =
      std::max(output.stats.peak_edges, graph.edge_count());
  output.sssp.status = sparse.sssp.status;
  if (sparse.sssp.status == SsspStatus::reachable_negative_cycle) {
    output.witness = std::move(sparse.witness);
    return output;
  }

  output.sssp.distance.assign(
      graph.vertex_count(), DistanceLabel{DistanceKind::unreachable, 0});
  for (const VertexDistance &label : sparse.sssp.distance) {
    output.sssp.distance[label.vertex] =
        DistanceLabel{DistanceKind::finite, label.distance};
  }
  return output;
}

SolverResult
detail::dense_from_sparse(const DirectedGraph &graph, Vertex source, SolverStats stats,
                          bool try_queue) {
  return expand_result(graph, compact_distances(graph, source, stats, 0, Constructor::batch,
                                                true, try_queue));
}

SolverResult detail::scaling_only(const DirectedGraph &graph, Vertex source, Split split) {
  const auto mode = split == Split::aligned ? Constructor::aligned
                   : split == Split::exact ? Constructor::batch : Constructor::adaptive;
  return expand_result(graph, compact_distances(graph, source, {}, 0, mode, false));
}

SolverResult
reference::aligned_shortest_paths(const DirectedGraph &graph, Vertex source) {
  return expand_result(graph, aligned_shortest_paths_sparse(graph, source));
}

SolverResult
reference::shortest_paths(const DirectedGraph &graph, Vertex source) {
  SolverResult result;
  auto labels = detail::alternating_distances(graph, source, result.stats);
  if (!labels) labels = queue_certificate(graph, source, result.stats);
  if (labels) {
    result.sssp.distance = std::move(*labels);
    return result;
  }
  return detail::dense_from_sparse(graph, source, result.stats, skipped_input_scans(result.stats));
}

#ifndef MIKAN_USE_VERIFIED
SolverResult shortest_paths(const DirectedGraph &graph, Vertex source) {
  return reference::shortest_paths(graph, source);
}

SparseSolverResult shortest_paths_sparse(const DirectedGraph &graph,
                                         Vertex source) {
  return reference::shortest_paths_sparse(graph, source);
}
#endif

} // namespace mikan
