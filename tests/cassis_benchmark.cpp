// Optional adapter to the SEA 2025 authors' BCF solver. It computes a
// potential on every component, so use it only on the paper fixtures,
// all of whose vertices are reachable. The timer includes graph conversion.
#include "mikan/mikan.hpp"
#include "algorithms.h"

mikan::SolverResult cassis_paper_instance(const mikan::DirectedGraph& input, mikan::Vertex source) {
  // Match data/queries/norm_bcf_vs_gor_queries.txt, including default seeds.
  config::diam_apprx = 1;
  config::k_factor = 40;
  config::cutedges = 5;
  std::vector<FullEdge> edges;
  edges.reserve(input.edge_count());
  for (const auto& e : input.edges()) edges.emplace_back(e.from, e.to, e.weight);
  Graph graph(input.vertex_count(), edges);
  const auto distances = computeSSSP(SSSPAlg::BCF, graph, source);
  mikan::SolverResult result;
  if (!distances) {
    result.sssp.status = mikan::SsspStatus::reachable_negative_cycle;
    return result;
  }
  result.sssp.distance.reserve(distances->size());
  for (const auto d : *distances) {
    const auto kind = d == c::infty ? mikan::DistanceKind::unreachable : mikan::DistanceKind::finite;
    result.sssp.distance.push_back({kind, d});
  }
  return result;
}
