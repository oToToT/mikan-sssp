#include "reference/scaling.hpp"

#include "reference/cycle.hpp"

#include <algorithm>
#include <functional>
#include <limits>
#include <queue>
#include <stdexcept>
#include <type_traits>

namespace mikan::detail {

Scaling::Scaling(const Graph &graph, SolverStats &statistics)
    : g(graph), stats(statistics), mass(g.order.size()), member(mass.size()),
      index(mass.size()), seen(mass.size()), banned{Vertices(mass.size()), Vertices(mass.size())},
      cost(g.edges.size()), distance(mass.size()), ball_queue(mass.size() / 8) {
  for (V i = 0; i < mass.size(); ++i)
    mass[i] = 1 + g.adj[0][i].size() + g.adj[1][i].size();
  log_mass = std::max(1U, bits(volume(g.order) - 1));
}

std::size_t Scaling::renew(Vertices &marks, std::size_t &epoch) {
  if (epoch == missing - 1) {
    std::fill(marks.begin(), marks.end(), 0);
    epoch = 0;
  }
  return ++epoch;
}

std::size_t Scaling::region(const Vertices &vertices) {
  const auto t = renew(member, region_epoch);
  for (V i = 0; i < vertices.size(); ++i) {
    member[vertices[i]] = t;
    index[vertices[i]] = i;
  }
  return t;
}

std::size_t Scaling::volume(const Vertices &vs) const {
  std::size_t sum = 0;
  for (V v : vs) sum += mass[v];
  return sum;
}

// The last improvement at v used an edge u -> v. Later decreases at
// u preserve label[u] + cost(u,v) <= label[v]. Find any such edge in
// the current region only on failure, with one scan per visited row.
void Scaling::failed(const Vertices &vs, const Labels &labels, V v) {
  Vertices position(vs.size(), missing), walk;
  while (position[v] == missing) {
    position[v] = walk.size();
    walk.push_back(vs[v]);
    if (labels[v] == 0) break;
    V pred = missing;
    for (auto [u, e] : g.adj[1][vs[v]]) {
      ++stats.edge_scans;
      if (member[u] == region_epoch && labels[index[u]] + cost[e] <= labels[v]) {
        pred = index[u];
        break;
      }
    }
    if (pred == missing) throw std::logic_error("negative label has no predecessor");
    v = pred;
  }
  if (labels[v] != 0) {
    walk.erase(walk.begin(), walk.begin() + position[v]);
    walk.push_back(vs[v]);
  }
  std::reverse(walk.begin(), walk.end());
  if (labels[v] == 0) close_path(g, cost, stats, walk);
  throw NegativeCycle{connect_cycle(g, stats, extract_cycle(g, stats, walk))};
}

// Settle only complete distance layers when comparing a core with its pad.
Ball Scaling::ball(V center, int side, std::size_t region_id, std::size_t excluded,
                   Weight cap, std::size_t budget) {
  return ball_from(&center, 1, side, region_id, excluded, cap, budget);
}

Ball Scaling::ball_from(const V *seeds, std::size_t count, int side, std::size_t region_id,
                        std::size_t excluded, Weight cap, std::size_t budget) {
  if (aligned_queue)
    return ball_from(*aligned_queue, seeds, count, side, region_id, excluded, cap, budget);
  if (batch_queue)
    return ball_from(*batch_queue, seeds, count, side, region_id, excluded, cap, budget);
  auto &queue = static_cast<V>(cap) <= mass.size() / 8 ? ball_queue : *outer_queue;
  return ball_from(queue, seeds, count, side, region_id, excluded, cap, budget);
}

// The seeds are distinct current vertices. An unfinished layer cannot
// certify a block, even if the last settled vertex has the same distance.
template<class Queue>
Ball Scaling::ball_from(Queue &queue, const V *seeds, std::size_t count, int side,
                        std::size_t region_id, std::size_t excluded, Weight cap, std::size_t budget) {
  queue.clear();
  const auto t = renew(seen, ball_epoch);
  for (std::size_t i = 0; i < count; ++i) {
    const V v = seeds[i];
    queue.push({0, v});
    seen[v] = t;
    distance[v] = 0;
  }
  Ball result;
  while (!queue.empty()) {
    const auto [key, v] = queue.pop();
    const auto k = static_cast<Weight>(key);
    if (distance[v] != k) continue;
    if (mass[v] > budget) {
      result.incomplete_at = k;
      break;
    }
    budget -= mass[v];
    result.points.emplace_back(k, v);
    for (auto [u, id] : g.adj[side][v]) {
      ++stats.edge_scans;
      if (member[u] != region_id || banned[side][u] == excluded) continue;
      const auto length = std::max<Weight>(0, cost[id]);
      Weight next;
      if constexpr (std::is_same_v<Queue, BallAlignedQueue>)
        next = static_cast<Weight>(queue.arrival(key, static_cast<V>(length), static_cast<V>(cap)));
      else
        next = k + length;
      if (next <= cap && (seen[u] != t || next < distance[u])) {
        seen[u] = t;
        distance[u] = next;
        queue.push({static_cast<V>(next), u});
      }
    }
  }
  return result;
}

void Scaling::reserve_ban_marks() {
  if (ban_epoch >= missing - 4) {
    for (auto &side : banned) std::fill(side.begin(), side.end(), 0);
    ban_epoch = 0;
  }
}

// `ascent` is the caller's lower bound on the positive cost that a walk
// pays between two forced ascents. It justifies `bound`. Self checks test it.
Labels Scaling::merge(const Vertices &vs, const std::vector<Solved> &children, std::size_t bound,
                      Weight ascent) {
  ++stats.ordered_merges;
  const auto r = region(vs);
  std::vector<std::vector<std::pair<V, V>>> copies(vs.size()); // (color, copy)
  Vertices original;
  Labels offsets;
  Weight shift = 0;
  for (V color = 0; color < children.size(); ++color) {
    const auto &child = children[color];
    shift += 2 * static_cast<Weight>(child.vertices.size()) + 2;
    for (V i = 0; i < child.vertices.size(); ++i) {
      const V u = index[child.vertices[i]];
      copies[u].emplace_back(color, original.size());
      original.push_back(u);
      offsets.push_back(shift + child.values[i]);
    }
  }
  using Arc = std::pair<V, Weight>;
  // Choosing the largest legal destination color preserves every possible
  // descending continuation. Memberships at both endpoints are sorted.
  std::vector<std::vector<Arc>> down(original.size());
  std::vector<Edge> edges;
  for (V u = 0; u < vs.size(); ++u) {
    for (auto [w, e] : g.adj[0][vs[u]]) {
      ++stats.edge_scans;
      if (member[w] != r) continue;
      const V v = index[w];
      edges.push_back({u, v, cost[e]});
      const auto &heads = copies[v];
      V eligible = 0;
      for (auto [color, from] : copies[u]) {
        while (eligible < heads.size() && heads[eligible].first <= color) ++eligible;
        if (eligible) {
          const V to = heads[eligible - 1].second;
          const Weight length = cost[e] + offsets[from] - offsets[to];
          if (length < 0) throw std::logic_error("infeasible child potential");
          down[from].emplace_back(to, length);
        }
      }
    }
  }
  if (self_checks && ascent > 1) check_ascents(vs, r, copies, original.size(), ascent);
  stats.peak_vertices = std::max(stats.peak_vertices, original.size());
  std::size_t arc_count = 0;
  for (const auto &row : down) arc_count += row.size();
  stats.peak_edges = std::max(stats.peak_edges, arc_count);
  const Weight floor = -2 * static_cast<Weight>(vs.size());
  const Weight low = floor - shift;
  Labels labels(vs.size(), 0), key(original.size());
  V changed = missing;
  // Each closure traverses a descending segment. The synchronous physical
  // sweep can then cross one cut before the next closure.
  for (V round = 0; round <= std::min(bound, vs.size() - 1); ++round) {
    std::vector<Vertices> buckets(static_cast<V>(1 - low));
    for (V i = 0; i < original.size(); ++i) {
      key[i] = labels[original[i]] - offsets[i];
      buckets[static_cast<V>(key[i] - low)].push_back(i);
    }
    for (V i = 0; i < buckets.size(); ++i) {
      const auto level = low + static_cast<Weight>(i);
      auto &bucket = buckets[i];
      while (!bucket.empty()) {
        const V u = bucket.back();
        bucket.pop_back();
        if (key[u] != level) continue;
        for (auto [v, length] : down[u]) {
          ++stats.edge_scans;
          const Weight next = level + length;
          if (next < key[v]) {
            key[v] = next;
            buckets[static_cast<V>(next - low)].push_back(v);
          }
        }
      }
    }
    // Finish the projection before following a predecessor. Its tail
    // may belong to a copy whose improved label is still to be read.
    V below = missing;
    for (V i = 0; i < key.size(); ++i) {
      auto &out = labels[original[i]];
      if (key[i] + offsets[i] < out) {
        out = key[i] + offsets[i];
        if (out < floor) below = original[i];
      }
    }
    if (below != missing) failed(vs, labels, below);
    Labels next = labels;
    changed = missing;
    for (const auto &e : edges) {
      ++stats.edge_scans;
      if (labels[e.from] + e.weight < next[e.to]) {
        next[e.to] = labels[e.from] + e.weight;
        changed = e.to;
        if (next[e.to] < floor) failed(vs, next, e.to);
      }
    }
    if (changed == missing) {
      merge_rounds = round + 1;
      return labels;
    }
    labels.swap(next);
  }
  failed(vs, labels, changed);
}

// Self check: the copies of the merge with the positive parts of the costs,
// and `missing` as the head where a walk of that color is forced to ascend.
// Between two such ascents a walk pays at least `ascent`.
void Scaling::check_ascents(const Vertices &vs, std::size_t region_id,
                            const std::vector<std::vector<std::pair<V, V>>> &copies,
                            std::size_t count, Weight ascent) {
  using Arc = std::pair<V, Weight>;
  std::vector<std::vector<Arc>> walk(count);
  for (V u = 0; u < vs.size(); ++u) {
    for (auto [w, e] : g.adj[0][vs[u]]) {
      if (member[w] != region_id) continue;
      const auto &heads = copies[index[w]];
      V eligible = 0;
      for (auto [color, from] : copies[u]) {
        while (eligible < heads.size() && heads[eligible].first <= color) ++eligible;
        walk[from].emplace_back(eligible ? heads[eligible - 1].second : missing,
                                std::max<Weight>(0, cost[e]));
      }
    }
  }
  // A descent starts in the highest color of its first vertex.
  std::vector<Weight> paid(count, std::numeric_limits<Weight>::max());
  std::priority_queue<HeapEntry, std::vector<HeapEntry>, std::greater<HeapEntry>> heap;
  for (const auto &list : copies) {
    if (list.empty()) throw std::logic_error("a merge does not cover its piece");
    paid[list.back().second] = 0;
    heap.emplace(0, list.back().second);
  }
  while (!heap.empty()) {
    const auto [key, from] = heap.top();
    heap.pop();
    if (key != paid[from]) continue;
    for (auto [to, climb] : walk[from]) {
      if (to == missing) {
        if (key + climb < ascent) throw std::logic_error("an ascent is cheaper than promised");
      } else if (key + climb < paid[to]) {
        paid[to] = key + climb;
        heap.emplace(paid[to], to);
      }
    }
  }
  ++stats.deep_checked_merges;
}

Labels Scaling::potential(const Vertices &vs, std::size_t d, unsigned depth) {
  ++stats.recursion_calls;
  stats.max_recursion_depth = std::max<std::uint64_t>(stats.max_recursion_depth, depth);
  const auto r = region(vs);
  const auto n = vs.size();
  d = std::min(d, 4 * n);
  Labels labels(n, 0);
  const Weight floor = -2 * static_cast<Weight>(n);
  V changed = missing;
  for (V pass = 0; pass < (n <= 16 ? n : 2); ++pass) {
    changed = missing;
    for (V i = 0; i < n; ++i) {
      for (auto [v, e] : g.adj[0][vs[i]]) {
        ++stats.edge_scans;
        if (member[v] != r) continue;
        Weight next = labels[i] + cost[e];
        auto &target = labels[index[v]];
        if (next < target) {
          target = next;
          changed = index[v];
          if (next < floor) failed(vs, labels, changed);
        }
      }
    }
    if (changed == missing) return labels;
  }
  if (n <= 16 || d < 2) failed(vs, labels, changed);
  return correct(vs, d, depth);
}

void Scaling::prepare_deficits() {
  if (bit_lengths.empty()) {
    bit_lengths.resize(volume(g.order) + 1);
    for (V i = 1; i < bit_lengths.size(); ++i) bit_lengths[i] = 1 + bit_lengths[i / 2];
  }
}

// Compact vertices are numbered on discovery, and edges are grouped by
// tail. Each non-source row therefore has an incoming discovery edge from
// an earlier row. Its representative is fixed before we scan its edges.
unsigned Scaling::residue_bits(unsigned cap, std::vector<std::uint64_t> &sums) const {
  sums.assign(g.order.size(), 0);
  std::vector<bool> assigned(sums.size());
  assigned[0] = true;
  unsigned h = cap;
  auto mask = h == std::numeric_limits<std::uint64_t>::digits ? UINT64_MAX : (UINT64_C(1) << h) - 1;
  for (const auto &e : g.edges) {
    assigned[e.from] = true;
    const auto candidate = sums[e.from] + static_cast<std::uint64_t>(e.weight);
    if (!assigned[e.to]) {
      assigned[e.to] = true;
      sums[e.to] = candidate;
    } else {
      while ((candidate ^ sums[e.to]) & mask) {
        mask >>= 1;
        if (--h == 0) return 0;
      }
    }
  }
  return h;
}

std::vector<Wide> Scaling::solve() {
  const V n = mass.size();
  const unsigned full_shift = bits(n) + 1;
  std::vector<std::uint64_t> sums;
  constexpr unsigned digits = std::numeric_limits<std::uint64_t>::digits;
  const unsigned h = residue_bits(std::min(full_shift, digits), sums);
  const auto mask = h == digits ? UINT64_MAX : (UINT64_C(1) << h) - 1;
  const unsigned shift = full_shift - h;
  stats.saved_scale_bits = h;
  std::uint64_t negative = 0;
  std::vector<Wide> scaled;
  scaled.reserve(g.edges.size());
  for (const auto &e : g.edges) {
    scaled.push_back(scale_up(e.weight, shift));
    if (e.weight < 0)
      negative = std::max(negative, UINT64_C(0) - static_cast<std::uint64_t>(e.weight));
  }
  std::vector<Wide> price(n);
  // Capping keeps local arithmetic small. A simple cycle using a capped
  // edge stays positive even after subtracting one from every edge.
  const Weight limit = static_cast<Weight>(4 * n + 4);
  const bool already_feasible = negative == 0 || (shift <= 1 && negative <= (2U >> shift));
  const unsigned scales = already_feasible ? 0 : bits(negative) + shift;
  for (unsigned j = scales; j-- > 0;) {
    ++stats.integer_scales;
    for (auto &p : price) p = scale_up(p, 1);
    for (V i = 0; i < cost.size(); ++i) {
      const auto &e = g.edges[i];
      const Wide tail = add_wide(add_wide(floor_shift(scaled[i], j), 2), price[e.from]);
      const Wide c = subtract_wide(tail, price[e.to]);
      cost[i] = limit < c ? limit : narrow_distance(c);
      if (cost[i] < -2) throw std::logic_error("infeasible bit-scaling potential");
    }
    auto correction = potential(g.order, 4 * n, 0);
    for (V i = 0; i < n; ++i) {
      const V v = g.order[i];
      price[v] = add_wide(price[v], correction[i]);
    }
  }

  using Entry = std::pair<Wide, V>;
  std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> heap;
  std::vector<Wide> dist(n);
  std::vector<bool> finite(n);
  finite[0] = true;
  heap.emplace(0, 0);
  while (!heap.empty()) {
    auto [key, u] = heap.top();
    heap.pop();
    if (!(dist[u] == key)) continue;
    for (auto [v, id] : g.adj[0][u]) {
      ++stats.edge_scans;
      const Wide tail = add_wide(add_wide(scaled[id], 2), price[u]);
      const Wide length = subtract_wide(tail, price[v]);
      if (length < 0) throw std::logic_error("negative final reduced cost");
      const Wide next = add_wide(key, length);
      if (!finite[v] || next < dist[v]) {
        finite[v] = true;
        dist[v] = next;
        heap.emplace(next, v);
      }
    }
  }
  for (V v = 0; v < n; ++v) {
    const Wide rounded = floor_shift(subtract_wide(add_wide(dist[v], price[v]), price[0]), shift);
    dist[v] = h ? round_down_residue(rounded, sums[v], mask) : rounded;
  }
  return dist;
}

} // namespace mikan::detail
