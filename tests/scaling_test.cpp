// Tests of the shared core of the reference solver (src/reference/scaling.hpp):
// checked arithmetic, bit scaling with residues, the ordered merge and the
// negative-cycle witness of a failed correction.
#include "reference/band.hpp"
#include "solver_fixtures.hpp"

#include <gtest/gtest.h>

#include <algorithm>

namespace mikan::detail {
namespace {

// The core without a split, for merges and for trials that fail before one.
struct TestScaling : Scaling {
  using Scaling::Scaling;

  Labels correct(const Vertices &, std::size_t, unsigned) override {
    throw std::logic_error("the core tests reach no split");
  }

  Labels merge_on_weights(const Vertices &vertices, const std::vector<Solved> &children, V bound = 0) {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    return merge(vertices, children, bound);
  }

  Labels trial_on_weights(const Vertices &vertices, V d) {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    return potential(vertices, d, 0);
  }
};

TEST(Scaling, ResidueScaling) {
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
    auto answer = BandSplit(graph, stats).solve();
    const unsigned shift = full - h;
    if (stats.saved_scale_bits != h || stats.integer_scales != (shift <= 1 ? 0 : shift + 1))
      throw std::runtime_error("residue certificate used the wrong number of scales");
    for (auto [v, i] : graph.ids)
      if (narrow_distance(answer[i]) != -static_cast<Weight>(v))
        throw std::runtime_error("incorrect signed residue rounding");
    input.add_edge(n - 1, n - 1, -gap);
    Graph cyclic(input, 0);
    try {
      BandSplit(cyclic, stats).solve();
    } catch (const NegativeCycle &) {
      continue;
    }
    throw std::runtime_error("residue scaling masked a negative cycle");
  }
}

TEST(Scaling, CycleReconstruction) {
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
  TestScaling instance(graph, stats);
  Vertices vertices;
  std::vector<Solved> singletons;
  for (V v = 1; v < n; ++v) {
    vertices.push_back(graph.ids.at(v));
    singletons.push_back({{graph.ids.at(v)}, {0}});
  }
  std::reverse(vertices.begin(), vertices.end());
  for (bool trial : {false, true}) {
    try {
      if (trial) instance.trial_on_weights(vertices, 1);
      else instance.merge_on_weights(vertices, singletons, 2);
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

TEST(Scaling, IntegerOverlap) {
  DirectedGraph input(5);
  for (V i = 0; i < 4; ++i) input.add_edge(i, i + 1, -2);
  Graph graph(input, 0);
  SolverStats stats;
  TestScaling instance(graph, stats);
  // At vertex 1 choosing the lowest possible color strands the path before
  // vertex 2. Its four edges have to fit into a single descending segment.
  std::vector<Solved> children{{{1, 3, 4}, {0, 0, -2}}, {{1, 2, 3}, {0, -2, -4}},
                               {{0, 1, 3}, {0, -2, 0}}};
  if (instance.merge_on_weights(graph.order, children) != Labels{0, -2, -4, -6, -8})
    throw std::runtime_error("overlapping copy graph failed to recover a descending path");
}
} // namespace
} // namespace mikan::detail
