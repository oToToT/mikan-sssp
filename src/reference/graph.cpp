#include "reference/graph.hpp"

#include <algorithm>
#include <deque>

namespace mikan::detail {

Graph::Graph(const DirectedGraph &input, V source) {
  struct Frame { V vertex; EdgeIdRange row; std::size_t next; };
  ids.emplace(source, 0);
  Vertices names{source};
  std::vector<Frame> stack{{0, input.outgoing_edges(source), 0}};
  while (!stack.empty()) {
    auto &top = stack.back();
    if (top.next == top.row.size()) {
      order.push_back(top.vertex);
      stack.pop_back();
      continue;
    }
    V target = input.edge(top.row.begin()[top.next++]).to;
    if (ids.emplace(target, names.size()).second) {
      const auto v = names.size();
      names.push_back(target);
      stack.push_back({v, input.outgoing_edges(target), 0});
    }
  }
  std::reverse(order.begin(), order.end());
  for (auto &side : adj) side.resize(names.size());
  Vertices last(names.size(), missing);
  for (V u = 0; u < names.size(); ++u) {
    for (auto id : input.outgoing_edges(names[u])) {
      const Edge &e = input.edge(id);
      const V v = ids.at(e.to);
      const auto old = last[v];
      if (old != missing && edges[old].from == u) {
        if (e.weight < edges[old].weight) {
          edges[old].weight = e.weight;
          input_id[old] = id;
        }
      } else {
        last[v] = edges.size();
        adj[0][u].emplace_back(v, edges.size());
        adj[1][v].emplace_back(u, edges.size());
        edges.push_back({u, v, e.weight});
        input_id.push_back(id);
      }
    }
  }
}

std::optional<std::vector<Wide>> Graph::ordered_distances(SolverStats &stats) const {
  std::vector<Wide> labels(order.size());
  std::vector<bool> finite(order.size());
  finite[0] = true;
  for (V u : order) {
    if (!finite[u]) continue;
    for (auto [v, id] : adj[0][u]) {
      ++stats.edge_scans;
      const Wide value = add_wide(labels[u], edges[id].weight);
      if (!finite[v] || value < labels[v]) {
        labels[v] = value;
        finite[v] = true;
      }
    }
  }
  for (const auto &e : edges) {
    ++stats.edge_scans;
    if (!finite[e.to] || add_wide(labels[e.from], e.weight) < labels[e.to])
      return std::nullopt;
  }
  return labels;
}

std::optional<std::vector<Wide>> Graph::queue_distances(std::uint64_t budget, SolverStats &stats) const {
  std::vector<Wide> labels(order.size());
  std::vector<bool> finite(order.size()), queued(order.size());
  std::deque<V> queue{0};
  finite[0] = queued[0] = true;
  while (!queue.empty()) {
    const V u = queue.front();
    queue.pop_front();
    queued[u] = false;
    const auto &row = adj[0][u];
    if (row.size() > budget) return std::nullopt;
    budget -= row.size();
    for (auto [v, id] : row) {
      ++stats.edge_scans;
      const Wide value = add_wide(labels[u], edges[id].weight);
      if (finite[v] && labels[v] <= value) continue;
      labels[v] = value;
      finite[v] = true;
      if (!queued[v]) {
        queue.push_back(v);
        queued[v] = true;
      }
    }
  }
  stats.queue_scan_solved = true;
  return labels;
}

} // namespace mikan::detail
