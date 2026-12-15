// Differential test of the public solver, the LLVM program exported from the
// proof, against Bellman-Ford and the C++ reference. The theorem mikan_library
// covers the program; this checks the glue: the 256-bit adapter, the C interface
// of native/mikan.h, the frees, the class check and the mapping to exceptions.
#include <cstdint>
#include <limits>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

#include "mikan.h"
#include "mikan/mikan.hpp"
#include "three_vertex_inputs.hpp"

#include <gtest/gtest.h>

namespace {

constexpr mikan::Weight class_limit = mikan::Weight{1} << 32;

void check(bool ok, const std::string &what) {
  if (!ok) throw std::runtime_error(what);
}

bool same_dense(const mikan::SsspResult &a, const mikan::SsspResult &b) {
  if (a.status != b.status) return false;
  if (a.status == mikan::SsspStatus::reachable_negative_cycle) return true;
  if (a.distance.size() != b.distance.size()) return false;
  for (std::size_t v = 0; v < a.distance.size(); ++v) {
    if (a.distance[v].kind != b.distance[v].kind) return false;
    if (a.distance[v].kind == mikan::DistanceKind::finite && a.distance[v].value != b.distance[v].value)
      return false;
  }
  return true;
}

// The sparse answer lists the finite labels of the dense one in vertex order.
bool same_sparse(const mikan::SparseSsspResult &sparse, const mikan::SsspResult &dense) {
  if (sparse.status != dense.status) return false;
  if (dense.status == mikan::SsspStatus::reachable_negative_cycle) return sparse.distance.empty();
  std::size_t i = 0;
  for (mikan::Vertex v = 0; v < dense.distance.size(); ++v) {
    if (dense.distance[v].kind != mikan::DistanceKind::finite) continue;
    if (i == sparse.distance.size() || sparse.distance[i].vertex != v ||
        sparse.distance[i].distance != dense.distance[v].value)
      return false;
    ++i;
  }
  return i == sparse.distance.size();
}

// A simple cycle of input arcs with negative total, reachable from the source,
// whose mean no reachable cycle undercuts: after subtracting the mean from
// every weight, Bellman-Ford finds no reachable negative cycle.
void check_cycle(const mikan::DirectedGraph &g, mikan::Vertex s, const std::vector<mikan::EdgeId> &cycle) {
  const auto k = static_cast<mikan::Weight>(cycle.size());
  check(k >= 1 && cycle.size() <= g.vertex_count(), "cycle length out of range");
  std::set<mikan::Vertex> starts;
  mikan::Weight total = 0;
  for (std::size_t i = 0; i < cycle.size(); ++i) {
    const auto &e = g.edge(cycle[i]);
    check(e.to == g.edge(cycle[(i + 1) % cycle.size()]).from, "cycle is not closed");
    starts.insert(e.from);
    total += e.weight;
  }
  check(starts.size() == cycle.size(), "cycle is not simple");
  check(total < 0, "cycle is not negative");
  mikan::DirectedGraph shifted(g.vertex_count());
  for (const auto &e : g.edges()) shifted.add_edge(e.from, e.to, k * e.weight - total);
  const auto r = mikan::bellman_ford(shifted, s);
  check(r.status == mikan::SsspStatus::success, "a reachable cycle has a smaller mean");
  check(r.distance[*starts.begin()].kind == mikan::DistanceKind::finite, "cycle is not reachable");
}

void check_against_bellman_ford(const mikan::DirectedGraph &g, mikan::Vertex s, const std::string &what) {
  const auto expect = mikan::bellman_ford(g, s);
  const auto dense = mikan::shortest_paths(g, s);
  check(same_dense(dense.sssp, expect), what + ": dense answer differs");
  const auto sparse = mikan::shortest_paths_sparse(g, s);
  check(same_sparse(sparse.sssp, expect), what + ": sparse answer differs");
  if (expect.status == mikan::SsspStatus::reachable_negative_cycle) {
    check_cycle(g, s, dense.witness.cycle);
    check_cycle(g, s, sparse.witness.cycle);
  } else {
    check(dense.witness.cycle.empty() && sparse.witness.cycle.empty(), what + ": witness on success");
  }
}

template<class Exception, class Call>
void check_throws(Call call, const std::string &what) {
  bool threw = false;
  try {
    call();
  } catch (const Exception &) {
    threw = true;
  }
  check(threw, what);
}

mikan::DirectedGraph random_graph(std::mt19937_64 &rng, std::size_t n, std::size_t m, int low, int high) {
  mikan::DirectedGraph g(n);
  for (std::size_t i = 0; i < m; ++i)
    g.add_edge(rng() % n, rng() % n, low + static_cast<int>(rng() % static_cast<unsigned>(high - low + 1)));
  return g;
}

TEST(VerifiedSolver, ThreeVertexInputs) {
  for_each_three_vertex_input([&](const mikan::DirectedGraph &graph, mikan::Vertex source) {
    check_against_bellman_ford(graph, source, "three-vertex input");
  });
}

TEST(VerifiedSolver, RandomGraphs) {
  std::mt19937_64 rng(20261215);
  std::size_t cycles = 0, solved = 0;
  for (int round = 0; round < 400; ++round) {
    const std::size_t n = 1 + rng() % 60;
    const std::size_t m = rng() % (4 * n + 1);
    const int low = round % 3 == 0 ? -3 : (round % 3 == 1 ? -1 : 0);
    const auto g = random_graph(rng, n, m, low, 20);
    const mikan::Vertex s = rng() % n;
    check_against_bellman_ford(g, s, "round " + std::to_string(round));
    const auto reference = mikan::reference::shortest_paths(g, s).sssp;
    check(same_dense(reference, mikan::shortest_paths(g, s).sssp), "reference differs in round " + std::to_string(round));
    ++(reference.status == mikan::SsspStatus::success ? solved : cycles);
  }
  check(cycles > 20 && solved > 20, "test graphs are not varied enough");
}

TEST(VerifiedSolver, ChainsAndRings) {
  // A long chain with spokes, and a long negative cycle.
  for (std::size_t n : {64u, 1000u}) {
    mikan::DirectedGraph chain(n + 5); // five unreachable vertices
    for (std::size_t v = n - 1; v > 0; --v) chain.add_edge(0, v, 2 * static_cast<mikan::Weight>(n));
    for (unsigned parity : {0u, 1u})
      for (std::size_t v = n - 1; v > 0; --v)
        if ((v & 1) == parity) chain.add_edge(v - 1, v, -1);
    for (std::size_t v = 1; v < n; ++v) chain.add_edge(v, v - 1, 2);
    check_against_bellman_ford(chain, 0, "spoked chain");
    mikan::DirectedGraph ring(n);
    for (std::size_t v = 0; v < n; ++v) ring.add_edge(v, (v + 1) % n, v + 1 == n ? -1 : 0);
    check_against_bellman_ford(ring, n / 2, "long ring");
  }
}

TEST(VerifiedSolver, InputClassBoundary) {
  // The boundary of the input class n + m + source + 8 + largest < 2^32, with
  // distances beyond 32 bits.
  mikan::DirectedGraph pair(3);
  pair.add_edge(0, 1, -(class_limit - 14));
  pair.add_edge(1, 2, -(class_limit - 14));
  const auto far = mikan::shortest_paths(pair, 0).sssp;
  check(far.status == mikan::SsspStatus::success &&
            far.distance[2].value == -2 * (class_limit - 14),
        "distance at the class boundary differs");
  pair.add_edge(2, 2, 1);
  check_throws<std::length_error>([&] { (void)mikan::shortest_paths(pair, 0); },
                                  "input outside the class accepted");
  mikan::DirectedGraph loop(1);
  loop.add_edge(0, 0, -(class_limit - 11));
  check(mikan::shortest_paths_sparse(loop, 0).sssp.status == mikan::SsspStatus::reachable_negative_cycle,
        "negative loop at the class boundary missed");
  mikan::DirectedGraph extreme(2);
  extreme.add_edge(0, 1, std::numeric_limits<mikan::Weight>::min());
  check_throws<std::length_error>([&] { (void)mikan::shortest_paths_sparse(extreme, 0); },
                                  "64-bit weight accepted");
  mikan::DirectedGraph huge(std::numeric_limits<mikan::Vertex>::max());
  huge.add_edge(1, 7, -2);
  check_throws<std::length_error>([&] { (void)mikan::shortest_paths_sparse(huge, 1); },
                                  "huge vertex count accepted");

  mikan::DirectedGraph small(2);
  small.add_edge(0, 1, 1);
  check_throws<std::out_of_range>([&] { (void)mikan::shortest_paths(small, 2); }, "invalid source accepted");
  check_throws<std::out_of_range>([&] { (void)mikan::shortest_paths_sparse(small, 2); },
                                  "invalid source accepted");
}

TEST(VerifiedSolver, CInterface) {
  // The C interface rejects null pointers before it reads the arcs. An empty
  // arc list may be null.
  mikan_result r;
  check(mikan_solve(1, 0, 0, nullptr, nullptr) == MIKAN_INVALID, "null result accepted");
  check(mikan_solve(2, 1, 0, nullptr, &r) == MIKAN_INVALID && !r.reach && !r.distance && !r.cycle,
        "null arcs accepted");
  check(mikan_solve(1, 0, 0, nullptr, &r) == MIKAN_DISTANCES && r.reach[0] && r.distance[0] == 0,
        "empty arc list rejected");
  mikan_result_free(&r);
}
} // namespace
