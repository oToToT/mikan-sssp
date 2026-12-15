#pragma once

// The witness of a failed correction: a negative cycle of the input.

#include "reference/graph.hpp"

namespace mikan::detail {

struct NegativeCycle { NegativeCycleWitness witness; };

void close_path(const Graph &g, const Labels &cost, SolverStats &stats, Vertices &walk);
std::vector<EdgeId> extract_cycle(const Graph &g, SolverStats &stats, const Vertices &walk);
NegativeCycleWitness connect_cycle(const Graph &g, SolverStats &stats, std::vector<EdgeId> cycle);

} // namespace mikan::detail
