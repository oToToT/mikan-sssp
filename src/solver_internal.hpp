#pragma once

#include "mikan/mikan.hpp"

#include <optional>
#include <vector>

namespace mikan::detail {

// Exercise the first peeling stage at accessible graph sizes.
SparseSolverResult local_sparse(const DirectedGraph& graph, Vertex source);
SparseSolverResult staged_sparse(const DirectedGraph& graph, Vertex source);
// The local split with a peel and its two merges (Section 5.4 of paper/paper.tex), without the FIFO
// repair of the reference entry, for paired comparisons with the two above.
SparseSolverResult band_sparse(const DirectedGraph& graph, Vertex source);
// Force the deep split to gain two bits per long merge for regression tests.
SparseSolverResult deep_sparse(const DirectedGraph& graph, Vertex source);

// The dense DFS/scaling path also serves as the control in paired benchmarks.
SolverResult dense_from_sparse(const DirectedGraph& graph, Vertex source,
                               SolverStats stats = {});
// Compare the three splits on the same scaling path, bypassing all
// distance certificates (including the one after compaction).
enum class Split { aligned, exact, local };
SolverResult scaling_only(const DirectedGraph& graph, Vertex source, Split split);
std::optional<std::vector<DistanceLabel>> alternating_distances(
    const DirectedGraph& graph, Vertex source, SolverStats& stats);

} // namespace mikan::detail
