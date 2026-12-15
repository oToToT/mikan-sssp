#include "reference/cycle.hpp"

#include <algorithm>

namespace mikan::detail {

// A failed merge may give a simple path rather than a predecessor cycle.
// In that case the diameter invariant gives a return walk with positive
// length at most the number of edges of the path (see the witness lemma).
// Look in the whole reachable graph, including vertices outside the merge.
void close_path(const Graph &g, const Labels &cost, SolverStats &stats, Vertices &walk) {
  const V start = walk.back(), goal = walk.front(), limit = walk.size() - 1;
  Vertices dist(g.order.size(), missing), parent(g.order.size(), missing);
  std::vector<Vertices> buckets(limit + 1);
  dist[start] = 0;
  buckets[0].push_back(start);
  for (V d = 0; d <= limit; ++d) {
    auto &bucket = buckets[d];
    while (!bucket.empty()) {
      const V u = bucket.back();
      bucket.pop_back();
      if (dist[u] != d) continue;
      if (u == goal) {
        const auto base = walk.size();
        for (V x = goal; x != start; x = parent[x]) walk.push_back(x);
        std::reverse(walk.begin() + base, walk.end());
        return;
      }
      for (auto [v, e] : g.adj[0][u]) {
        ++stats.edge_scans;
        const auto length = static_cast<V>(std::max<Weight>(0, cost[e]));
        if (length > limit - d || d + length >= dist[v]) continue;
        dist[v] = d + length;
        parent[v] = u;
        buckets[dist[v]].push_back(v);
      }
    }
  }
  throw std::logic_error("missing return walk for failed correction");
}

// Erasing each simple cycle pays for scanning its edges once. The closed
// walk has correction cost below its edge count, so some simple cycle has
// that property too and must be negative under the original weights.
std::vector<EdgeId> extract_cycle(const Graph &g, SolverStats &stats, const Vertices &walk) {
  Vertices position(g.order.size(), missing);
  std::vector<EdgeId> path;
  position[walk.front()] = 0;
  for (V i = 1; i < walk.size(); ++i) {
    const V u = walk[i - 1], v = walk[i];
    // Each of the two simple paths visits a tail at most once. There is
    // exactly one compact arc for this ordered pair.
    EdgeId id = missing;
    for (auto [head, e] : g.adj[0][u]) {
      ++stats.edge_scans;
      if (head == v) {
        id = e;
        break;
      }
    }
    if (id == missing) throw std::logic_error("missing predecessor edge");
    path.push_back(id);
    const V first = position[v];
    if (first == missing) {
      position[v] = path.size();
      continue;
    }
    Wide weight = 0;
    for (V j = first; j < path.size(); ++j) {
      ++stats.edge_scans;
      const auto &e = g.edges[path[j]];
      weight = add_wide(weight, e.weight);
      if (j != first) position[e.from] = missing;
    }
    if (weight < 0) return {path.begin() + first, path.end()};
    path.resize(first);
  }
  throw std::logic_error("failed correction has no negative simple cycle");
}

// Enter at the first cycle vertex reached by BFS. Rotate the cycle there
// and translate both lists back to the actual minimum-weight input arcs.
NegativeCycleWitness connect_cycle(const Graph &g, SolverStats &stats, std::vector<EdgeId> cycle) {
  Vertices entry(g.order.size(), missing), parent(g.order.size(), missing), queue{0};
  for (V i = 0; i < cycle.size(); ++i) entry[g.edges[cycle[i]].from] = i;
  for (V i = 0; i < queue.size(); ++i) {
    const V u = queue[i];
    if (entry[u] != missing) {
      NegativeCycleWitness result;
      for (V v = u; v != 0; v = g.edges[parent[v]].from)
        result.path.push_back(g.input_id[parent[v]]);
      std::reverse(result.path.begin(), result.path.end());
      std::rotate(cycle.begin(), cycle.begin() + entry[u], cycle.end());
      for (auto &id : cycle) id = g.input_id[id];
      result.cycle = std::move(cycle);
      return result;
    }
    for (auto [v, e] : g.adj[0][u]) {
      ++stats.edge_scans;
      if (v == 0 || parent[v] != missing) continue;
      parent[v] = e;
      queue.push_back(v);
    }
  }
  throw std::logic_error("compact cycle is unreachable");
}

} // namespace mikan::detail
