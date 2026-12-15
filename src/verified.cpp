#include "mikan/mikan.hpp"

#include "mikan.h"

#include <new>
#include <stdexcept>
#include <vector>

// The public entry points run native/generated/mikan_witness.ll through the C
// interface of native/mikan.h. This file only converts types; it is not verified.

namespace mikan {
namespace {

struct Answer {
  mikan_result result{};
  mikan_status status;
  ~Answer() { mikan_result_free(&result); }
};

// Runs the solver and reports the answers outside the contract as exceptions.
void solve(const DirectedGraph &graph, Vertex source, Answer &answer) {
  if (source >= graph.vertex_count()) throw std::out_of_range("source vertex is outside the graph");
  const auto &edges = graph.edges();
  std::vector<mikan_arc> arcs;
  arcs.reserve(edges.size());
  for (const auto &e : edges) arcs.push_back({e.from, e.to, e.weight});
  answer.status = mikan_solve(graph.vertex_count(), arcs.size(), source, arcs.data(), &answer.result);
  switch (answer.status) {
  case MIKAN_DISTANCES:
  case MIKAN_NEGATIVE_CYCLE: return;
  case MIKAN_INVALID: throw std::invalid_argument("an endpoint or the source is outside the graph");
  case MIKAN_TOO_LARGE:
    throw std::length_error("outside the verified input class: n + m + source + 8 + the largest "
                            "endpoint or |weight| must be below 2^32");
  case MIKAN_NO_MEMORY: throw std::bad_alloc();
  default: throw std::logic_error("the verified solver broke its contract");
  }
}

// The solver returns the arcs of the cycle as triples. Each is an input arc and
// the cycle is simple, so the scans below read each tail's arcs at most once.
std::vector<EdgeId> cycle_ids(const DirectedGraph &graph, const mikan_result &r) {
  std::vector<EdgeId> ids;
  for (std::uint64_t i = 0; i < r.cycle_length; ++i) {
    const auto &a = r.cycle[i];
    bool found = false;
    for (EdgeId id : graph.outgoing_edges(a.tail)) {
      const auto &e = graph.edge(id);
      if (e.to == a.head && e.weight == a.weight) {
        ids.push_back(id);
        found = true;
        break;
      }
    }
    if (!found) throw std::logic_error("the verified solver reported an arc outside the input");
  }
  return ids;
}

} // namespace

SolverResult shortest_paths(const DirectedGraph &graph, Vertex source) {
  Answer answer;
  solve(graph, source, answer);
  SolverResult out;
  out.stats.peak_vertices = graph.vertex_count();
  out.stats.peak_edges = graph.edge_count();
  if (answer.status == MIKAN_NEGATIVE_CYCLE) {
    out.sssp.status = SsspStatus::reachable_negative_cycle;
    out.witness.cycle = cycle_ids(graph, answer.result);
    return out;
  }
  out.sssp.distance.assign(graph.vertex_count(), DistanceLabel{});
  for (Vertex v = 0; v < graph.vertex_count(); ++v)
    if (answer.result.reach[v])
      out.sssp.distance[v] = {DistanceKind::finite, answer.result.distance[v]};
  return out;
}

SparseSolverResult shortest_paths_sparse(const DirectedGraph &graph, Vertex source) {
  Answer answer;
  solve(graph, source, answer);
  SparseSolverResult out;
  out.stats.peak_vertices = graph.vertex_count();
  out.stats.peak_edges = graph.edge_count();
  if (answer.status == MIKAN_NEGATIVE_CYCLE) {
    out.sssp.status = SsspStatus::reachable_negative_cycle;
    out.witness.cycle = cycle_ids(graph, answer.result);
    return out;
  }
  for (Vertex v = 0; v < graph.vertex_count(); ++v)
    if (answer.result.reach[v]) out.sssp.distance.push_back({v, answer.result.distance[v]});
  return out;
}

} // namespace mikan
