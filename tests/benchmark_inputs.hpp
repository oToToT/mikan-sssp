#pragma once

#include "mikan/graph.hpp"

#include <algorithm>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

namespace paper_inputs {

// Spokes from the source and alternating descending chains: the scan cannot
// finish, so the scaling loop and the recursive potential run.
inline mikan::DirectedGraph spoked_chain(std::size_t n) {
  mikan::DirectedGraph g(n);
  for (std::size_t v = n - 1; v > 0; --v) g.add_edge(0, v, 2 * static_cast<mikan::Weight>(n));
  for (unsigned parity : {0u, 1u})
    for (std::size_t v = n - 1; v > 0; --v)
      if ((v & 1) == parity) g.add_edge(v - 1, v, -1);
  for (std::size_t v = 1; v < n; ++v) g.add_edge(v, v - 1, 2);
  return g;
}

// A random graph with a feasible price: reduced weights are non-negative, so
// distances exist, but edges are negative and arrive in random order.
inline mikan::DirectedGraph priced_random(std::size_t n, std::size_t m, unsigned seed) {
  std::mt19937_64 rng(seed);
  std::vector<mikan::Weight> price(n);
  for (auto &p : price) p = static_cast<mikan::Weight>(rng() % 1000);
  mikan::DirectedGraph g(n);
  for (std::size_t v = 1; v < n; ++v) {
    const std::size_t u = rng() % v;
    g.add_edge(u, v, price[v] - price[u] + static_cast<mikan::Weight>(rng() % 5));
  }
  while (g.edge_count() < m) {
    const std::size_t u = rng() % n, v = rng() % n;
    g.add_edge(u, v, price[v] - price[u] + static_cast<mikan::Weight>(rng() % 50));
  }
  return g;
}

inline mikan::DirectedGraph negative_dag(std::size_t n, std::size_t m, unsigned seed) {
  std::mt19937_64 rng(seed);
  mikan::DirectedGraph g(n);
  for (std::size_t v = 1; v < n; ++v) g.add_edge(v - 1, v, -static_cast<mikan::Weight>(rng() % 100));
  while (g.edge_count() < m) {
    std::size_t u = rng() % n, v = rng() % n;
    if (u == v) continue;
    if (u > v) std::swap(u, v);
    g.add_edge(u, v, static_cast<mikan::Weight>(rng() % 200) - 100);
  }
  return g;
}

// The same DAG in topological tail order. Reordering is outside solve time.
inline mikan::DirectedGraph by_tail(const mikan::DirectedGraph &graph) {
  mikan::DirectedGraph ordered(graph.vertex_count());
  for (std::size_t u = 0; u < graph.vertex_count(); ++u) {
    for (const auto id : graph.outgoing_edges(u)) {
      const auto &edge = graph.edge(id);
      ordered.add_edge(edge.from, edge.to, edge.weight);
    }
  }
  return ordered;
}

inline mikan::DirectedGraph with_cycle(std::size_t n, unsigned seed) {
  auto g = priced_random(n, 4 * n, seed);
  g.add_edge(n / 2, n / 3, -1'000'000);
  g.add_edge(n / 3, n / 2, -1'000'000);
  return g;
}

// The odd self-loop changes the lattice but cannot change a shortest path.
inline mikan::DirectedGraph residue_chain(bool odd) {
  constexpr mikan::Weight n = 16384, gap = 4 * n;
  mikan::DirectedGraph g(n);
  for (mikan::Weight v = n - 1; v > 0; --v) g.add_edge(0, v, gap - v);
  for (int parity : {0, 1})
    for (mikan::Weight v = n - 1; v > 0; --v)
      if ((v & 1) == parity) g.add_edge(v - 1, v, -1);
  for (mikan::Weight v = 1; v < n; ++v) g.add_edge(v, v - 1, 1);
  g.add_edge(n - 1, n - 1, gap + odd);
  return g;
}

inline mikan::DirectedGraph sample_graph(const std::string &family) {
  if (family == "lattice" || family == "lattice-odd") return residue_chain(family == "lattice-odd");
  if (family == "spoked") return spoked_chain(16'384);
  if (family == "large") return spoked_chain(262'144);
  if (family == "priced") return priced_random(20'000, 100'000, 1);
  if (family == "cycle") return with_cycle(20'000, 4);
  if (family == "dag") return negative_dag(50'000, 200'000, 3);
  if (family == "ordered") return by_tail(negative_dag(50'000, 200'000, 3));
  throw std::invalid_argument("unknown sample family " + family);
}

} // namespace paper_inputs
