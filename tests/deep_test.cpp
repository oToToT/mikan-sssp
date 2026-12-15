// Tests of the deep split (src/reference/scaling.hpp).
// The test class derives from the solver to reach its protected members.
#include "solver_fixtures.hpp"

#include <gtest/gtest.h>

namespace mikan::detail {
namespace {

struct TestDeep : Scaling {
  TestDeep(const Graph &graph, SolverStats &stats, unsigned test_cutoff = 0)
      : Scaling(graph, stats, test_cutoff, Constructor::deep) {}

  // Bands of positive width at accessible sizes (the actual bit length for L
  // and b = 1), and the bits of the deep split. Every choice keeps the merges exact.
  void shrink_deep_parameters(std::size_t G, unsigned bits_gained) {
    const std::size_t L = std::max(1U, bits(volume(g.order) - 1));
    std::size_t e = 0;
    while ((std::size_t{1} << e) * G < 2 * 12 * L) ++e;
    band_parameters(L, G, 1, e);
    deep_parameters(bits_gained, std::size_t{1} << (2 * bits_gained));
  }

  // Coarse grids, so that shells and bands are several units wide on small
  // graphs. A block that fails while the deficit is positive more than doubles
  // the mass when G >= unit, so the actual bit length bounds their number, and
  // any H >= 1 gives a thin block by the pigeonhole principle.
  void coarse_deep_parameters(std::size_t unit, std::size_t G, std::size_t H,
                              unsigned bits_gained) {
    if (G < unit) throw std::logic_error("coarse parameters need G >= unit");
    band_L = std::max(1U, bits(volume(g.order) - 1));
    band_G = G;
    band_unit = unit;
    band_N = band_L + 3;
    band_H = H;
    deep_parameters(bits_gained, std::size_t{1} << (2 * bits_gained));
  }

  void check_multilevel() {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    const auto d = 4 * g.order.size();
    const auto labels = deep(g.order, d, 0);
    Vertices position(g.order.size());
    for (V i = 0; i < position.size(); ++i) position[g.order[i]] = i;
    for (const auto &edge : g.edges)
      if (labels[position[edge.to]] > labels[position[edge.from]] + edge.weight)
        throw std::runtime_error("multilevel reconstruction returned an infeasible potential");
  }
};

TEST(DeepSplit, Fixtures) {
  SolverStats stats;
  // The clique fixtures of the staged check at the real parameters, where
  // bands have width zero: restarts, wide cuts and the heavy outcome.
  for (V clusters : {1, 3, 8, 32}) {
    Graph graph(cliques(clusters), 0);
    for (unsigned gained : {2, 4})
      TestDeep(graph, stats, gained).check_multilevel();
  }
  if (!stats.deep_frontiers || !stats.deep_restarts || !stats.deep_heavy || !stats.deep_wide_cuts)
    throw std::runtime_error("deep fixtures missed a constructor outcome");
  // Shells and bands of positive width: the actual bit length for L with a
  // wide band, and coarse grids. One call on restricted costs at a time.
  SolverStats wide;
  for (int shape = 0; shape < 6; ++shape)
    for (int prices = 0; prices < 5; ++prices)
      for (V n : {600, 1500, 4000}) {
        const auto input = deep_fixture(shape, prices, n, 1 + n % 7);
        Graph graph(input, 0);
        const std::size_t L = std::max(1U, bits(graph.order.size() + 2 * graph.edges.size() - 1));
        for (int grid = 0; grid < 4; ++grid)
          for (unsigned gained : {2, 4, 8}) {
            TestDeep instance(graph, wide, gained);
            if (grid == 0) instance.shrink_deep_parameters(24 * L, gained);
            if (grid == 1) instance.coarse_deep_parameters(1, 2, 2, gained);
            if (grid == 2) instance.coarse_deep_parameters(2, 4, 3, gained);
            if (grid == 3) instance.coarse_deep_parameters(3, 3, 1, gained);
            instance.check_multilevel();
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
}

// Whole solves through every scaling round, against Bellman-Ford.
TEST(DeepSplit, WholeSolves) {
  const auto inputs = whole_solve_inputs();
  SolverStats wide;
  for (std::size_t trial = 0; trial < inputs.size(); ++trial) {
    const auto &input = inputs[trial];
    const auto oracle = bellman_ford(input, 0);
    Graph graph(input, 0);
    const std::size_t L = std::max(1U, bits(graph.order.size() + 2 * graph.edges.size() - 1));
    const unsigned gained = 2 << (trial % 3);
    for (int grid = 0; grid < 3; ++grid) {
      TestDeep instance(graph, wide, gained);
      if (grid == 0) instance.shrink_deep_parameters(24 * L, gained);
      if (grid == 1) instance.coarse_deep_parameters(1, 2, 2, gained);
      if (grid == 2) instance.coarse_deep_parameters(2, 4, 3, gained);
      check_solve(instance, graph, oracle);
    }
  }
}
} // namespace
} // namespace mikan::detail
