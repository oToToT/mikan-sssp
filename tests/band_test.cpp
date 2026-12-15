// Tests of the local split with a peel (src/reference/band.hpp).
// The test class derives from the split to reach its protected members.
#include "reference/band.hpp"
#include "solver_fixtures.hpp"

#include <gtest/gtest.h>

namespace mikan::detail {
namespace {

struct TestBand : BandSplit {
  using BandSplit::BandSplit;

  // Accessible graph sizes reach bands of positive width only with the actual
  // bit length for L and b = 1. Every parameter choice keeps the merges exact;
  // the block count N still covers every mass sequence up to 2^L.
  void shrink_band_parameters(std::size_t G) {
    const std::size_t L = std::max(1U, bits(volume(g.order) - 1));
    std::size_t e = 0;
    while ((std::size_t{1} << e) * G < 2 * 12 * L) ++e;
    band_parameters(L, G, 1, e);
  }

  std::size_t band_width(std::size_t d) const {
    return fraction(d, band_G, radius_divisor * 4 * band_G * band_N);
  }

  void check_band() {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    const auto labels = band(g.order, 4 * g.order.size(), 0);
    Vertices position(g.order.size());
    for (V i = 0; i < position.size(); ++i) position[g.order[i]] = i;
    for (const auto &edge : g.edges)
      if (labels[position[edge.to]] > labels[position[edge.from]] + edge.weight)
        throw std::runtime_error("band reconstruction returned an infeasible potential");
  }
};

TEST(BandSplit, Band) {
  SolverStats stats;
  // The clique fixtures of the staged check: heavy pieces and light cliques
  // separated by expensive arcs, at the real parameters (bands of width zero).
  for (V clusters : {1, 3, 8, 32}) {
    Graph graph(cliques(clusters), 0);
    TestBand(graph, stats).check_band();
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
      TestBand instance(graph, stats);
      const std::size_t L = std::max(1U, bits(n + 2 * graph.edges.size() - 1));
      instance.shrink_band_parameters(24 * L * width);
      if (!instance.band_width(4 * n))
        throw std::runtime_error("band fixture has zero root width");
      instance.check_band();
    }
    if (stats.band_inner_merges == before)
      throw std::runtime_error("wide bands missed the inner merge");
  }
}
} // namespace
} // namespace mikan::detail
