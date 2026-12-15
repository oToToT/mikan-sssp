#pragma once

#include "mikan/sssp.hpp"

#include <cstddef>
#include <cstdint>
#include <vector>

namespace mikan {

struct SolverStats {
  bool ordered_scan_solved = false;
  std::uint64_t integer_scales = 0;
  std::uint64_t recursion_calls = 0;
  std::uint64_t max_recursion_depth = 0;
  std::uint64_t ordered_merges = 0;
  // Edge examinations during search and relaxation, excluding preprocessing.
  std::uint64_t edge_scans = 0;
  // Largest individual graph encountered, including the input for dense output.
  std::size_t peak_vertices = 0;
  std::size_t peak_edges = 0;
  // Input-order probe. Includes a partial pass if a walk sum overflowed.
  unsigned alternating_passes = 0;
  bool alternating_scan_solved = false;
  bool queue_scan_solved = false;
  unsigned saved_scale_bits = 0;
  // Local shell exhaustion, completed staged outcomes, and abandoned attempts.
  std::uint64_t staged_fallbacks = 0, staged_frontiers = 0, staged_heavy = 0, staged_restarts = 0;
  // Local splits with a peel (Section 5.4 of paper/paper.tex) with a light or a heavy outcome, the
  // merges on the union of the bands and on the whole piece, and the largest
  // number of rounds either kind of merge used.
  std::uint64_t band_light = 0, band_heavy = 0, band_inner_merges = 0, band_outer_merges = 0;
  std::uint64_t band_inner_rounds = 0, band_outer_rounds = 0;
  // The deep split: completed divisions, heavy outcomes, restarts,
  // wide cuts and those with a nonempty band, and the deepest level of a
  // division, overall and among the cuts with a nonempty band.
  std::uint64_t deep_frontiers = 0, deep_heavy = 0, deep_restarts = 0;
  std::uint64_t deep_wide_cuts = 0, deep_wide_bands = 0, deep_levels = 0, deep_band_levels = 0;
  // Final merges with two or more wide cuts outward, and inward.
  std::uint64_t deep_out_chains = 0, deep_in_chains = 0;
  // The split of Mikan (Section 7). A rejected division either shrinks the
  // remainder or ends with two heavy searches from the same seed set.
  std::uint64_t batch_divisions = 0, batch_retries = 0, batch_heavy = 0;
  std::uint64_t batch_tolerated = 0, batch_wide_cuts = 0, batch_skipped = 0;
  // Wide cuts with two peels (Sections 7.3 and 7.4): merges on the union of the outer
  // peels, their largest number of rounds, and cuts whose nonempty inner peel
  // is smaller than the outer one.
  std::uint64_t batch_middle_merges = 0, batch_middle_rounds = 0, batch_nested_peels = 0;
  // With the self checks of the tests on: merges whose bound on the cost of an
  // ascent was checked.
  std::uint64_t deep_checked_merges = 0;
};

// Original edge IDs in traversal order. On a negative answer from either
// reference solver, path leads from the source to the start of cycle.
// Both are simple and meet only there. The path may be empty. The verified
// solver leaves path empty and returns a cycle of minimum mean among the
// cycles reachable from the source.
struct NegativeCycleWitness {
  std::vector<EdgeId> path;
  std::vector<EdgeId> cycle;
};

struct SolverResult {
  SsspResult sssp;
  SolverStats stats;
  NegativeCycleWitness witness;
};

struct SparseSolverResult {
  SparseSsspResult sssp;
  SolverStats stats;
  NegativeCycleWitness witness;
};

// Both entry points return empty labels for a source-reachable negative cycle.
// They throw std::out_of_range for an invalid source.
//
// Built with Clang (CMake option MIKAN_VERIFIED), they run the LLVM program
// that Isabelle exports (native/mikan.h, theorem mikan_library in
// proof/main/Mikan_Theorems.thy). They accept the inputs with
// n + m + source + 8 + (largest endpoint or |weight|) < 2^32 and raise
// std::length_error for the others. The statistics record only the sizes. If
// memory runs out inside the solver the process aborts (native/mikan.h); only
// the glue around it reports std::bad_alloc.
// Without MIKAN_VERIFIED both entry points run mikan::reference, which throws
// std::overflow_error when a finite shortest distance is outside the signed
// 64-bit range.
[[nodiscard]] SolverResult
shortest_paths(const DirectedGraph &graph, Vertex source);

// Returns only source-reachable labels, sorted by vertex ID.
[[nodiscard]] SparseSolverResult
shortest_paths_sparse(const DirectedGraph &graph, Vertex source);

// The hand-written C++ solver, with full statistics. It runs Mikan. It is the
// reference in tests and benchmarks; with MIKAN_VERIFIED it is in the separate
// mikan_reference library target.
// Each entry returns a witness on a negative-cycle answer and leaves
// both lists empty on success. It requires signed 128-bit integers and throws
// std::range_error if an intermediate exceeds that range.
namespace reference {
[[nodiscard]] SolverResult
shortest_paths(const DirectedGraph &graph, Vertex source);
[[nodiscard]] SparseSolverResult
shortest_paths_sparse(const DirectedGraph &graph, Vertex source);

// The aligned variant rounds arrivals in all ball searches, including wide cuts.
// Distances and negative-cycle decisions have the same exact contract.
[[nodiscard]] SolverResult
aligned_shortest_paths(const DirectedGraph &graph, Vertex source);
[[nodiscard]] SparseSolverResult
aligned_shortest_paths_sparse(const DirectedGraph &graph, Vertex source);
} // namespace reference

} // namespace mikan
