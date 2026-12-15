#pragma once

// Inputs shared by the tests of the splits of the reference solver.
#include "reference/cycle.hpp"
#include "reference/scaling.hpp"

#include <stdexcept>
#include <vector>

namespace mikan::detail {

// Cliques of 16 vertices separated by expensive arcs supply compact pieces of
// several sizes. The price perturbation preserves a mean cycle cost of at least one.
inline DirectedGraph cliques(V clusters) {
  const V width = 16, n = width * clusters;
  DirectedGraph input(n);
  for (V g = 0; g < clusters; ++g) {
    V start = g * width;
    for (V u = 0; u < width; ++u)
      for (V v = 0; v < width; ++v)
        if (u != v) input.add_edge(start + u, start + v, 1 + Weight(v % 4) - Weight(u % 4));
    input.add_edge(start, (start + width) % n, 4 * n);
  }
  return input;
}

// Inputs for the deep split. An edge costs max(-2, c + p(u) - p(v)) with
// c >= 1, so every cycle costs at least its length and every edge at least
// -2. Prices that fall steadily along the vertex order give long negative
// walks, and random prices give walks that turn often.
inline DirectedGraph deep_fixture(int shape, int prices, V n, std::uint64_t seed) {
  DirectedGraph input(n);
  std::uint64_t state = seed * 0x9E3779B97F4A7C15ULL + n + 16 * shape + prices;
  const auto next = [&] {
    state = state * 6364136223846793005ULL + 1442695040888963407ULL;
    return static_cast<Weight>(state >> 33);
  };
  std::vector<Weight> price(n);
  for (V v = 0; v < n; ++v) {
    if (prices == 0) price[v] = next() % 3;
    else if (prices == 1) price[v] = (v ? price[v - 1] : 0) - next() % 4;
    else if (prices == 2) price[v] = (v ? price[v - 1] : 0) + (next() % 8 < 5 ? -3 : 9) * (next() % 2);
    else price[v] = next() % (prices == 3 ? 24 : static_cast<Weight>(n));
  }
  const auto edge = [&](V u, V v, Weight c) {
    input.add_edge(u, v, std::max<Weight>(-2, c + price[u] - price[v]));
  };
  if (shape == 0) {
    // A two-way path with chords: balls grow slowly, so cuts are light at every level.
    for (V v = 1; v < n; ++v) {
      edge(v - 1, v, 1 + next() % 4);
      edge(v, v - 1, 1 + next() % 4);
    }
    for (V i = 0; i < n; ++i) {
      const V u = static_cast<V>(next()) % n, v = (u + 1 + static_cast<V>(next()) % 8) % n;
      edge(u, v, 1 + 2 * ((u > v ? u - v : v - u) + next() % 4));
    }
  } else if (shape == 1) {
    // Cliques of several sizes along a two-way path: compact pieces above the limit.
    V v = 0;
    for (V size = 2; v < n; size = 2 + (size * 5 + 3) % 23) {
      const V end = std::min(n, v + size);
      for (V a = v; a < end; ++a)
        for (V b = v; b < end; ++b)
          if (a != b) edge(a, b, 1 + next() % 3);
      if (end < n) {
        edge(end - 1, end, 1 + next() % 40);
        edge(end, end - 1, 1 + next() % 40);
      }
      v = end;
    }
  } else if (shape == 2) {
    // One dense block in the middle of a two-way path.
    const V size = std::max<V>(4, static_cast<V>(bits(n)) * 3), start = n / 2 - size / 2;
    for (V v = 1; v < n; ++v) {
      edge(v - 1, v, 1 + next() % 16);
      edge(v, v - 1, 1 + next() % 16);
    }
    for (V a = start; a < start + size; ++a)
      for (V b = start; b < start + size; ++b)
        if (a != b && (a + b) % 2) edge(a, b, 1 + next() % 2);
  } else if (shape == 4) {
    // Hubs on a two-way path of long edges. A source hub reaches every third
    // vertex cheaply and is hard to reach, and a sink hub is the reverse. So
    // around a source hub only the inward ball is small, and around a sink
    // hub only the outward ball.
    for (V v = 1; v < n; ++v) {
      edge(v - 1, v, 16 + next() % 16);
      edge(v, v - 1, 16 + next() % 16);
    }
    const V size = 6;
    for (V hub = 0; hub < 4; ++hub) {
      const V start = n * (hub < 2 ? 6 + hub : 12 + hub) / 20;
      for (V a = start; a < start + size; ++a)
        for (V b = start; b < start + size; ++b)
          if (a != b) edge(a, b, 1 + next() % 2);
      for (V v = hub; v < n; v += 3) {
        if (v >= start && v < start + size) continue;
        for (V a = start; a < start + 2; ++a)
          hub < 2 ? edge(a, v, 1 + next() % 2) : edge(v, a, 1 + next() % 2);
      }
    }
  } else if (shape == 5) {
    // Ten dense blocks, each a tenth of the mass, that only cheap one-way
    // edges join. A block is a compact piece, so each one becomes a stored
    // center, and its ball holds every block that it reaches or that reaches
    // it. Blocks 0 and 1 both reach block 2 and are cut outward. Blocks 4
    // and 5 are both reached from block 3, and they reach blocks 6 and 7, so
    // their outward balls are too heavy and they are cut inward. Two balls of
    // the same direction then share a block, the later cut gets only what the
    // earlier one left, and cheap edges join the two cores. So the order of
    // two cuts of the same direction matters.
    const V size = n / 10;
    const auto link = [&](V from, V to) {
      for (V i = 0; i < 3; ++i) edge(from * size + 1 + i, to * size + 1 + 2 * i, 1);
    };
    for (V block = 0; block < 10; ++block) {
      const V start = block * size, end = block == 9 ? n : start + size;
      for (V v = start; v < end; ++v) {
        edge(v, v + 1 < end ? v + 1 : start, 1);
        for (int i = 0; i < 8; ++i)
          edge(v, start + static_cast<V>(next()) % (end - start), 1 + next() % 2);
      }
      if (block) edge(0, start, 2 * static_cast<Weight>(n));
    }
    for (V source : {0, 1}) link(source, 2);
    for (V middle : {4, 5}) {
      link(3, middle);
      link(middle, 6);
      link(middle, 7);
    }
  } else if (shape == 6) {
    // Five dense blocks with most of the mass, each with a long two-way tail
    // of spaced vertices. The blocks are compact pieces, so a batch cuts wide
    // around each of them, and the tail fills both peels of that cut.
    const V size = n / 10;
    for (V block = 0; block < 5; ++block) {
      const V start = block * size, tail = 5 * size + block * size;
      for (V v = start; v < start + size; ++v) {
        edge(v, v + 1 < start + size ? v + 1 : start, 1);
        for (int i = 0; i < 8; ++i)
          edge(v, start + static_cast<V>(next()) % size, 1 + next() % 2);
      }
      if (block) edge(0, start, 2 * static_cast<Weight>(n));
      const V end = block == 4 ? n : tail + size;
      for (V v = tail; v < end; ++v) {
        const V before = v == tail ? start : v - 1;
        edge(before, v, 4 + next() % 8);
        edge(v, before, 4 + next() % 8);
      }
    }
  } else {
    // Hops on a ring whose costs grow with their length, with short cycles.
    for (V i = 0; i < 3 * n; ++i) {
      const V u = static_cast<V>(next()) % n;
      const V hop = 1 + static_cast<V>(next()) % (1 + static_cast<V>(next()) % 64);
      edge(u, (u + hop) % n, 1 + static_cast<Weight>(hop) * (1 + next() % 3));
      if (next() % 4 == 0) edge((u + hop) % n, u, 1 + next() % 8);
    }
    for (V v = 0; v < n; ++v) edge(v, (v + 1) % n, 1 + next() % 32);
  }
  return input;
}

// Random priced graphs for whole solves through every scaling round, some
// with a reachable negative cycle.
inline std::vector<DirectedGraph> whole_solve_inputs() {
  std::vector<DirectedGraph> inputs;
  std::uint64_t state = 99;
  const auto next = [&] {
    state = state * 6364136223846793005ULL + 1442695040888963407ULL;
    return static_cast<Weight>(state >> 33);
  };
  for (int trial = 0; trial < 60; ++trial) {
    const V n = 200 + static_cast<V>(next()) % 1800;
    DirectedGraph input(n);
    std::vector<Weight> price(n);
    for (auto &p : price) p = next() % 100000 - 50000;
    for (V v = 1; v < n; ++v) {
      const V u = trial % 2 ? v - 1 : static_cast<V>(next()) % v;
      input.add_edge(u, v, price[v] - price[u] + next() % 50);
      if (next() % 3) input.add_edge(v, u, price[u] - price[v] + next() % 50);
    }
    for (V i = 0; i < 2 * n; ++i) {
      const V u = static_cast<V>(next()) % n, v = static_cast<V>(next()) % n;
      input.add_edge(u, v, price[v] - price[u] + next() % 400);
    }
    if (trial % 10 == 9) {
      const auto e = input.edge(static_cast<EdgeId>(next()) % input.edge_count());
      input.add_edge(e.to, e.from, -e.weight - 1);
    }
    inputs.push_back(std::move(input));
  }
  return inputs;
}

// A whole solve against Bellman-Ford.
inline void check_solve(Scaling &instance, const Graph &graph, const SsspResult &oracle) {
  std::vector<Wide> values;
  bool cycle = false;
  try {
    values = instance.solve();
  } catch (const NegativeCycle &) {
    cycle = true;
  }
  if (cycle != (oracle.status == SsspStatus::reachable_negative_cycle))
    throw std::runtime_error("multilevel solve disagrees with Bellman-Ford on the cycle");
  if (cycle) return;
  for (auto [original, compact] : graph.ids)
    if (narrow_distance(values[compact]) != oracle.distance[original].value)
      throw std::runtime_error("multilevel solve disagrees with Bellman-Ford on a distance");
}

} // namespace mikan::detail
