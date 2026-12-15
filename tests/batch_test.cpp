// Tests of the batched split, exact and aligned (src/reference/scaling.hpp).
// The test class derives from the solver to reach its protected members.
#include "solver_fixtures.hpp"

#include <gtest/gtest.h>

#include <optional>

namespace mikan::detail {
namespace {

struct TestBatch : Scaling {
  TestBatch(const Graph &graph, SolverStats &stats, Constructor chosen = Constructor::batch)
      : Scaling(graph, stats, 0, chosen) {}

  void coarse_batch_parameters() {
    // With G >= unit every rejected light block more than doubles the
    // mass. Use the actual bit length and distinct short grids so that
    // both kinds of peel have positive thickness on small fixtures.
    const auto length = bits(volume(g.order));
    band_unit = 1;
    local_grid = {2, length + 2, 3, false, 0};
    wide_grid = {8, batch_tau + 3, 0, true, 3};
    ending_grid = {4, 0, 2, false, 1};
  }

  // Compare the four cursors with direct sums over all records. Check
  // the first passing index and all four output sets, including ties.
  std::size_t check_triple_cut(std::uint64_t state) {
    const auto next = [&] {
      state = state * 6364136223846793005ULL + 1442695040888963407ULL;
      return static_cast<std::size_t>(state >> 33);
    };
    std::size_t checked = 0, late_blocks = 0, late_runs = 0, late_skins = 0;
    for (int round = 0; round < 4000; ++round) {
      const std::size_t G = std::size_t{2} << next() % 4, inner = 1 + next() % G;
      const Grid grid{G, 1 + next() % 3, 0, true, inner};
      const auto S = 4 * G * grid.N, gap = next() % 3 ? next() % (40 * S) : next() % S;
      band_unit = 1 + next() % 400;
      Ball records;
      // A few records at the seeds, a cluster somewhere, and the rest spread out.
      std::vector<std::size_t> keys(1 + next() % mass.size());
      const auto cluster = next() % (gap + 1), spread = 1 + next() % (gap / 8 + 1);
      for (auto &key : keys) {
        const auto kind = next() % 8;
        key = kind == 0 ? 0 : kind < 5 ? std::min(gap, cluster + next() % spread) : next() % (gap + 1);
      }
      keys.front() = 0; // A completed trace always contains a seed.
      std::sort(keys.begin(), keys.end());
      for (V v = 0; v < keys.size(); ++v) records.points.emplace_back(static_cast<Weight>(keys[v]), v);
      const auto total = (4 + next() % 60) * volume(g.order), first = 4 * G * (next() % grid.N);
      const auto radius = [&](std::size_t i) { return static_cast<Weight>(gap * i / S); };
      const auto beta = [&](std::size_t i) {
        std::size_t sum = 0;
        for (auto [k, v] : records.points) if (k <= radius(i)) sum += mass[v];
        return sum;
      };
      const auto interval = [&](Weight lo, Weight hi) {
        Vertices vs;
        for (auto [k, v] : records.points) if (lo < k && k <= hi) vs.push_back(v);
        return vs;
      };
      // For a two-peel heavy ending, compare the three cursor passes
      // against independent counts over closed balls. Include ties and
      // identical adjacent radii. Translating the grid by D changes no gain.
      {
        const auto H = grid.N, t = beta(S), g = round % 2 ? 1 : G / 2;
        const auto runs = G / (2 * g), w = static_cast<std::size_t>(radius(G));
        const auto z = thin_cut(records, radius, w, t, Grid{G, 0, H, false, g});
        std::size_t k = 0, j = 0, l = 0;
        while (k < H && H * (beta(4 * G * (k + 1)) - beta(4 * G * k)) > t) ++k;
        const auto a = 4 * G * k + G;
        while (j < runs && H * runs * (beta(a + 4 * g * (j + 1)) - beta(a + 4 * g * j)) > t) ++j;
        const auto b = a + 4 * g * j + g;
        while (l < 2 * g && H * G * (beta(b + l + 1) - beta(b + l)) > t) ++l;
        const auto r = radius(b + l);
        if (k == H || j == runs || l == 2 * g ||
            z.core != interval(-1, r) || z.pad != interval(-1, radius(b + l + 1)) ||
            z.band != interval(r - radius(g), r + radius(g)) ||
            z.outer != interval(r - radius(G), r + radius(G)))
          throw std::runtime_error("thin cut disagrees with exhaustive search");
        late_blocks += k != 0;
        late_runs += j != 0;
        late_skins += l != 0;
      }
      std::optional<Cut> actual;
      try {
        actual = middle_cut(records, radius, first, total, radius(G), grid);
      } catch (const std::logic_error &) {
      }
      std::size_t i = first + G;
      for (; i < first + 3 * G; ++i) {
        const auto u = beta(i), allowance = u * (bits(total / u) - 1);
        if (2 * band_unit * (beta(i + 1) - u) <= allowance &&
            band_unit * (beta(i + inner) - beta(i - inner)) <= allowance * inner) break;
      }
      if (actual.has_value() != (i < first + 3 * G))
        throw std::runtime_error("middle cut disagrees with exhaustive search");
      if (!actual) continue;
      const auto r = radius(i), w = radius(G), h = radius(inner);
      if (actual->core != interval(-1, r) || actual->pad != interval(-1, radius(i + 1)) ||
          actual->band != interval(r - h, r + h) || actual->outer != interval(r - w, r + w))
        throw std::runtime_error("incorrect wide cut or peel endpoints");
      checked += i > first + G;
    }
    if (!late_blocks || !late_runs || !late_skins)
      throw std::runtime_error("thin-cut tests missed a rejection");
    return checked;
  }

  void check_shared_heavy() {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    prepare_deficits();
    aligned_queue.emplace(mass.size() / 4);
    const auto plan = shared_split(g.order, radius_divisor, 0);
    // Two outward singletons, two inward singletons, then a zero-cost
    // strongly connected remainder. Use compact vertices in reverse
    // DFS finish order, which differs from their original numbers.
    if (plan.padded.size() != 7 || plan.exact.size() != 7 || plan.order.size() != 13 ||
        plan.exact[0] != Vertices{g.order[0]} || plan.exact[1] != Vertices{g.order[1]} ||
        !plan.exact[2].empty() || !plan.exact[4].empty() ||
        plan.exact[5] != Vertices{g.order[3]} || plan.exact[6] != Vertices{g.order[2]} ||
        !plan.padded[3].half || plan.padded[3].center != g.order[4] ||
        plan.exact[3].size() != g.order.size() - 4)
      throw std::runtime_error("heavy ending discarded an earlier cut");
    for (V i = 0; i < plan.order.size(); ++i)
      if (plan.order[i].first != (i % 2 != 0) || plan.order[i].second != i / 2)
        throw std::runtime_error("shared split interleaved the cuts incorrectly");
  }

  void check_multilevel() {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    const auto d = 4 * g.order.size();
    const auto labels = batch(g.order, d, 0);
    Vertices position(g.order.size());
    for (V i = 0; i < position.size(); ++i) position[g.order[i]] = i;
    for (const auto &edge : g.edges)
      if (labels[position[edge.to]] > labels[position[edge.from]] + edge.weight)
        throw std::runtime_error("multilevel reconstruction returned an infeasible potential");
  }

  Labels trial_on_weights(const Vertices &vertices, V d) {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    return potential(vertices, d, 0);
  }
};

// Appendix A runs one complete correction, including its two trial
// passes. The path edges come first to fix the DFS and center orders.
TEST(BatchSplit, CallExample) {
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
  TestBatch instance(graph, s, Constructor::aligned);
  instance.coarse_batch_parameters();
  const auto answer = instance.trial_on_weights(graph.order, 4 * n);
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

TEST(BatchSplit, Fixtures) {
  SolverStats batch_stats, coarse;
  // The clique fixtures of the staged check at the real parameters, where
  // bands have width zero: restarts, wide cuts and the heavy outcome.
  for (V clusters : {1, 3, 8, 32}) {
    Graph graph(cliques(clusters), 0);
    TestBatch(graph, batch_stats).check_multilevel();
  }
  // Force the split even when the preliminary trial could finish early.
  // An 85-cycle has mass 255. A path on 86 vertices has mass 256.
  for (V n : {17, 43, 85, 86}) {
    DirectedGraph input(n);
    for (V v = 1; v < n; ++v) input.add_edge(v - 1, v, v % 3 ? -2 : 7);
    if (n != 86) input.add_edge(n - 1, 0, 7);
    Graph graph(input, 0);
    for (auto mode : {Constructor::batch, Constructor::aligned}) {
      SolverStats local;
      TestBatch(graph, local, mode).check_multilevel();
      if (!local.deep_levels || (local.batch_divisions == 0) != (n < 86) ||
          (n < 86 && local.deep_levels > 8))
        throw std::runtime_error("batch division at the small-region threshold");
    }
  }
  // Shells and bands of positive width on coarse grids.
  SolverStats aligned_stats;
  for (int shape = 0; shape < 7; ++shape)
    for (int prices = 0; prices < 5; ++prices)
      for (V n : {600, 1500, 4000}) {
        const auto input = deep_fixture(shape, prices, n, 1 + n % 7);
        Graph graph(input, 0);
        TestBatch(graph, batch_stats).check_multilevel();
        TestBatch batched(graph, coarse);
        batched.coarse_batch_parameters();
        batched.check_multilevel();
        TestBatch aligned(graph, aligned_stats, Constructor::aligned);
        aligned.coarse_batch_parameters();
        aligned.check_multilevel();
      }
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
}

// The choice of a cut of three widths, on records made up for the purpose.
TEST(BatchSplit, TripleCut) {
  DirectedGraph input(48);
  for (V v = 1; v < 48; ++v) input.add_edge(v - 1, v, 1);
  Graph graph(input, 0);
  SolverStats unused;
  if (TestBatch(graph, unused).check_triple_cut(7) < 100)
    throw std::runtime_error("wide cut fixtures rarely rejected the first index");
}

TEST(BatchSplit, SharedHeavy) {
  DirectedGraph input(64);
  input.add_edge(0, 1, 3);
  input.add_edge(1, 2, 3);
  input.add_edge(1, 3, 3);
  input.add_edge(2, 4, 0);
  input.add_edge(3, 4, 0);
  for (V v = 4; v < 64; ++v) input.add_edge(v, v + 1 < 64 ? v + 1 : 4, 0);
  Graph graph(input, 0);
  SolverStats unused;
  TestBatch(graph, unused, Constructor::aligned).check_shared_heavy();
}

// Whole solves through every scaling round, against Bellman-Ford.
TEST(BatchSplit, WholeSolves) {
  const auto inputs = whole_solve_inputs();
  SolverStats batch_stats, coarse;
  for (const auto &input : inputs) {
    const auto oracle = bellman_ford(input, 0);
    Graph graph(input, 0);
    for (int grid = 3; grid < 7; ++grid) {
      TestBatch instance(graph, grid == 3 ? batch_stats : coarse,
                         grid < 5 ? Constructor::batch : Constructor::aligned);
      if (grid == 4 || grid == 6) instance.coarse_batch_parameters();
      check_solve(instance, graph, oracle);
    }
  }
}
} // namespace
} // namespace mikan::detail
