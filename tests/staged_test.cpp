// Tests of the staged split and the short local split (src/reference/staged.hpp).
// The test class derives from the split to reach its protected members.
#include "reference/staged.hpp"
#include "solver_fixtures.hpp"

#include <gtest/gtest.h>

namespace mikan::detail {
namespace {

struct TestStaged : StagedSplit {
  using StagedSplit::StagedSplit;

  void check_stages(bool shorten_probe = false) {
    for (V i = 0; i < cost.size(); ++i) cost[i] = g.edges[i].weight;
    auto d = 4 * g.order.size();
    auto labels = shorten_probe ? adaptive(g.order, d, 0, 1) : staged(g.order, d, 0);
    Vertices position(g.order.size());
    for (V i = 0; i < position.size(); ++i) position[g.order[i]] = i;
    for (const auto &edge : g.edges)
      if (labels[position[edge.to]] > labels[position[edge.from]] + edge.weight)
        throw std::runtime_error("staged reconstruction returned an infeasible potential");
  }
};

TEST(StagedSplit, Stages) {
  SolverStats stats;
  // Cliques separated by expensive arcs supply compact pieces of several
  // sizes. The price perturbation preserves a mean cycle cost of at least one.
  for (V clusters : {1, 3, 8, 32}) {
    Graph graph(cliques(clusters), 0);
    for (unsigned cutoff : {2, 4, 8})
      TestStaged(graph, stats, cutoff, Constructor::staged).check_stages();
  }
  DirectedGraph path(256);
  for (V v = 1; v < path.vertex_count(); ++v) path.add_edge(v - 1, v, 1);
  path.add_edge(path.vertex_count() - 1, 0, 1);
  Graph path_graph(path, 0);
  TestStaged(path_graph, stats, 0, Constructor::adaptive).check_stages(true);
  if (!stats.staged_fallbacks) throw std::runtime_error("short-shell exhaustion missed the fallback");
  if (!stats.staged_frontiers || !stats.staged_restarts || !stats.staged_heavy)
    throw std::runtime_error("staged fixtures missed a constructor outcome");
}
} // namespace
} // namespace mikan::detail
