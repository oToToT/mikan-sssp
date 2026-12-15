#include "solver_internal.hpp"
#include "reference/batch.hpp"
#include "reference/cycle.hpp"
#include "reference/deep.hpp"
#include "reference/staged.hpp"

#include <algorithm>
#include <cstdint>
#include <deque>
#include <limits>
#include <optional>
#include <stdexcept>
#include <utility>
#include <vector>

namespace mikan {
using namespace detail;

// Bit scaling with the split that the constructor names.
static std::vector<Wide> solve_scaled(const Graph &graph, SolverStats &stats, unsigned cutoff,
                                      Constructor constructor) {
  switch (constructor) {
  case Constructor::staged:
  case Constructor::adaptive:
    return StagedSplit(graph, stats, cutoff, constructor).solve();
  case Constructor::band:
    return BandSplit(graph, stats).solve();
  case Constructor::deep:
    return DeepSplit(graph, stats, cutoff).solve();
  case Constructor::batch:
  case Constructor::aligned:
    return BatchSplit(graph, stats, constructor).solve();
  }
  throw std::logic_error("unknown constructor");
}

// The budget of the FIFO scan: 4m edge examinations.
static std::uint64_t queue_budget(const DirectedGraph &graph) {
  const std::uint64_t m = graph.edge_count();
  return m > std::numeric_limits<std::uint64_t>::max() / 4 ? std::numeric_limits<std::uint64_t>::max()
                                                           : 4 * m;
}

// The public entries skip both scans on the input edge list when the graph has
// more vertex IDs than edges plus one (alternating_distances), since dense
// labels would cost more than the edges. They pass this test to run the FIFO
// scan on the reachable part instead.
static bool skipped_input_scans(const SolverStats &stats) { return stats.alternating_passes == 0; }

static SparseSolverResult compact_distances(const DirectedGraph &input, Vertex source,
                                            SolverStats initial_stats, unsigned cutoff = 0,
                                            Constructor constructor = Constructor::batch,
                                            bool try_ordered = true, bool try_queue = false) {
  if (source >= input.vertex_count()) {
    throw std::out_of_range("source vertex is outside the graph");
  }
  static_assert(sizeof(V) <= sizeof(std::uint64_t), "indices must fit in 64 bits");
  Graph graph(input, source);
  SparseSolverResult result;
  result.stats = initial_stats;
  auto &stats = result.stats;
  stats.peak_vertices = std::max(stats.peak_vertices, graph.ids.size());
  stats.peak_edges = std::max(stats.peak_edges, graph.edges.size());
  auto values = try_ordered ? graph.ordered_distances(stats) : std::nullopt;
  stats.ordered_scan_solved = values.has_value();
  if (!values && try_queue) values = graph.queue_distances(queue_budget(input), stats);
  if (!values) {
    try {
      values = solve_scaled(graph, stats, cutoff, constructor);
    } catch (NegativeCycle &failure) {
      result.sssp.status = SsspStatus::reachable_negative_cycle;
      result.witness = std::move(failure.witness);
      return result;
    }
  }
  result.sssp.distance.reserve(graph.ids.size());
  for (auto [original, compact] : graph.ids)
    result.sssp.distance.push_back({original, narrow_distance((*values)[compact])});
  return result;
}

// A label always witnesses a source walk. Once the queue drains, every
// outgoing row has been checked since its tail's last improvement.
static std::optional<std::vector<DistanceLabel>>
queue_certificate(const DirectedGraph &graph, Vertex source, SolverStats &stats) {
  // The input-order passes stopped early. Either they never ran, and the scan
  // runs after compaction (skipped_input_scans), or a walk overflowed 64 bits,
  // and the full solver decides.
  if (stats.alternating_passes != 3) return std::nullopt;
  auto remaining = queue_budget(graph);
  std::vector<DistanceLabel> labels(graph.vertex_count());
  std::vector<bool> queued(labels.size());
  std::deque<Vertex> queue{source};
  labels[source] = {DistanceKind::finite, 0};
  queued[source] = true;
  try {
    while (!queue.empty()) {
      auto u = queue.front();
      queue.pop_front();
      queued[u] = false;
      auto row = graph.outgoing_edges(u);
      if (row.size() > remaining) return std::nullopt;
      remaining -= row.size();
      for (auto id : row) {
        ++stats.edge_scans;
        const auto &edge = graph.edge(id);
        auto next = checked_weight_add(labels[u].value, edge.weight);
        auto &head = labels[edge.to];
        if (head.kind == DistanceKind::finite && head.value <= next) continue;
        head = {DistanceKind::finite, next};
        if (!queued[edge.to]) {
          queue.push_back(edge.to);
          queued[edge.to] = true;
        }
      }
    }
  } catch (const std::overflow_error &) {
    return std::nullopt;
  }
  stats.queue_scan_solved = true;
  return labels;
}

static SparseSolverResult
sparse_solver(const DirectedGraph &input, Vertex source, unsigned cutoff, bool repair,
              Constructor constructor = Constructor::batch) {
  SparseSolverResult result;
  auto labels = detail::alternating_distances(input, source, result.stats);
  if (!labels && repair) labels = queue_certificate(input, source, result.stats);
  if (labels) {
    const auto reached = std::count_if(labels->begin(), labels->end(), [](const DistanceLabel &label) {
      return label.kind == DistanceKind::finite;
    });
    result.sssp.distance.reserve(reached);
    for (V v = 0; v < labels->size(); ++v) {
      if ((*labels)[v].kind == DistanceKind::finite)
        result.sssp.distance.push_back({v, (*labels)[v].value});
    }
    return result;
  }
  return compact_distances(input, source, result.stats, cutoff, constructor, true,
                           repair && skipped_input_scans(result.stats));
}

SparseSolverResult
reference::shortest_paths_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 0, true);
}

SparseSolverResult
reference::aligned_shortest_paths_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 0, true, Constructor::aligned);
}

SparseSolverResult
detail::staged_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 4, false, Constructor::staged);
}

SparseSolverResult
detail::local_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 0, false, Constructor::adaptive);
}

SparseSolverResult
detail::band_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 0, false, Constructor::band);
}

SparseSolverResult
detail::deep_sparse(const DirectedGraph &input, Vertex source) {
  return sparse_solver(input, source, 2, false, Constructor::deep);
}

static SolverResult expand_result(const DirectedGraph &graph, SparseSolverResult sparse) {
  SolverResult output;
  output.stats = sparse.stats;
  output.stats.peak_vertices =
      std::max(output.stats.peak_vertices, graph.vertex_count());
  output.stats.peak_edges =
      std::max(output.stats.peak_edges, graph.edge_count());
  output.sssp.status = sparse.sssp.status;
  if (sparse.sssp.status == SsspStatus::reachable_negative_cycle) {
    output.witness = std::move(sparse.witness);
    return output;
  }

  output.sssp.distance.assign(
      graph.vertex_count(), DistanceLabel{DistanceKind::unreachable, 0});
  for (const VertexDistance &label : sparse.sssp.distance) {
    output.sssp.distance[label.vertex] =
        DistanceLabel{DistanceKind::finite, label.distance};
  }
  return output;
}

SolverResult
detail::dense_from_sparse(const DirectedGraph &graph, Vertex source, SolverStats stats,
                          bool try_queue) {
  return expand_result(graph, compact_distances(graph, source, stats, 0, Constructor::batch,
                                                true, try_queue));
}

SolverResult detail::scaling_only(const DirectedGraph &graph, Vertex source, Split split) {
  const auto mode = split == Split::aligned ? Constructor::aligned
                   : split == Split::exact ? Constructor::batch : Constructor::adaptive;
  return expand_result(graph, compact_distances(graph, source, {}, 0, mode, false));
}

SolverResult
reference::aligned_shortest_paths(const DirectedGraph &graph, Vertex source) {
  return expand_result(graph, aligned_shortest_paths_sparse(graph, source));
}

SolverResult
reference::shortest_paths(const DirectedGraph &graph, Vertex source) {
  SolverResult result;
  auto labels = detail::alternating_distances(graph, source, result.stats);
  if (!labels) labels = queue_certificate(graph, source, result.stats);
  if (labels) {
    result.sssp.distance = std::move(*labels);
    return result;
  }
  return detail::dense_from_sparse(graph, source, result.stats, skipped_input_scans(result.stats));
}

#ifndef MIKAN_USE_VERIFIED
SolverResult shortest_paths(const DirectedGraph &graph, Vertex source) {
  return reference::shortest_paths(graph, source);
}

SparseSolverResult shortest_paths_sparse(const DirectedGraph &graph,
                                         Vertex source) {
  return reference::shortest_paths_sparse(graph, source);
}
#endif

} // namespace mikan
