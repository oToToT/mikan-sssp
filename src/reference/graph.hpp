#pragma once

#include "reference/common.hpp"

#include <array>
#include <map>
#include <optional>

namespace mikan::detail {

// Build only the reachable component, even for a huge sparse public ID space.
// DFS finish order also supplies one inexpensive candidate for exact distances.
struct Graph {
  std::map<V, V> ids;
  Vertices order;
  std::vector<Edge> edges;
  std::vector<EdgeId> input_id;
  std::array<Adjacency, 2> adj;
  Graph(const DirectedGraph &input, V source);
  std::optional<std::vector<Wide>> ordered_distances(SolverStats &stats) const;
  // The FIFO scan of the public entries (queue_certificate in src/mikan.cpp) on the
  // reachable part, for inputs on which it did not run before compaction.
  // It stops after `budget` edge examinations.
  std::optional<std::vector<Wide>> queue_distances(std::uint64_t budget, SolverStats &stats) const;
};

} // namespace mikan::detail
