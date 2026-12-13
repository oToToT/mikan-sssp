// Compares the public (machine-checked) solver with the C++ reference on the
// sparse and the dense contract: same answers, and the median time of repeated runs.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <stdexcept>
#include <string>
#include <vector>

#include "mikan/checked.hpp"
#include "benchmark_inputs.hpp"
#include "../src/solver_internal.hpp"

namespace {

template <class F> double median_ms(int reps, F f) {
  std::vector<double> samples;
  for (int rep = 0; rep < reps; ++rep) {
    const auto start = std::chrono::steady_clock::now();
    f();
    samples.push_back(
        std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count());
  }
  std::sort(samples.begin(), samples.end());
  return samples[samples.size() / 2];
}

bool same(const mikan::SparseSsspResult &a, const mikan::SparseSsspResult &b) {
  if (a.status != b.status || a.distance.size() != b.distance.size()) return false;
  for (std::size_t i = 0; i < a.distance.size(); ++i)
    if (a.distance[i].vertex != b.distance[i].vertex ||
        a.distance[i].distance != b.distance[i].distance)
      return false;
  return true;
}

bool same(const mikan::SsspResult &a, const mikan::SsspResult &b) {
  if (a.status != b.status || a.distance.size() != b.distance.size()) return false;
  for (std::size_t v = 0; v < a.distance.size(); ++v)
    if (a.distance[v].kind != b.distance[v].kind ||
        (a.distance[v].kind == mikan::DistanceKind::finite && a.distance[v].value != b.distance[v].value))
      return false;
  return true;
}

void compare(const std::string &name, const mikan::DirectedGraph &graph, int reps = 7) {
  const auto cpp = mikan::reference::shortest_paths_sparse(graph, 0).sssp;
  const auto ver = mikan::shortest_paths_sparse(graph, 0).sssp;
  if (!same(cpp, ver)) throw std::runtime_error("different sparse answers on " + name);
  const auto cpp_dense = mikan::reference::shortest_paths(graph, 0).sssp;
  const auto ver_dense = mikan::shortest_paths(graph, 0).sssp;
  if (!same(cpp_dense, ver_dense)) throw std::runtime_error("different dense answers on " + name);
  const double t_cpp = median_ms(reps, [&] { (void)mikan::reference::shortest_paths_sparse(graph, 0); });
  const double t_ver = median_ms(reps, [&] { (void)mikan::shortest_paths_sparse(graph, 0); });
  const double d_cpp = median_ms(reps, [&] { (void)mikan::reference::shortest_paths(graph, 0); });
  const double d_ver = median_ms(reps, [&] { (void)mikan::shortest_paths(graph, 0); });
  std::printf("%-16s n=%-7zu m=%-7zu sparse: C++ %8.2f ms verified %8.2f ms (%.2f)  "
              "dense: C++ %8.2f ms verified %8.2f ms (%.2f)\n",
              name.c_str(), graph.vertex_count(), graph.edge_count(), t_cpp, t_ver, t_ver / t_cpp, d_cpp,
              d_ver, d_ver / d_cpp);
}

void sample_sparse(const std::string &family, const std::string &mode) {
  const auto graph = paper_inputs::sample_graph(family);
  const bool time_cpp = mode != "--sample";
  const auto cpp = mikan::reference::shortest_paths_sparse;
  const auto verified = mikan::shortest_paths_sparse;
  const auto reference = (time_cpp ? verified : cpp)(graph, 0).sssp;
  auto timed_solver = time_cpp ? cpp : verified;
  if (mode == "--sample-checked") timed_solver = mikan::checked_adaptive_sssp_sparse;
  if (mode == "--sample-staged") timed_solver = mikan::detail::staged_sparse;
  if (mode == "--sample-local") timed_solver = mikan::detail::local_sparse;
  if (mode == "--sample-band") timed_solver = mikan::detail::band_sparse;
  auto solve = [&] { return timed_solver(graph, 0).sssp; };
  if (!same(reference, solve())) throw std::runtime_error("warmup differs on " + family);
  const auto start = std::chrono::steady_clock::now();
  const auto result = timed_solver(graph, 0);
  const auto elapsed = std::chrono::steady_clock::now() - start;
  if (!same(reference, result.sssp)) throw std::runtime_error("timed answer differs on " + family);
  std::printf("%s %.6f", family.c_str(), std::chrono::duration<double, std::milli>(elapsed).count());
  if (time_cpp && mode != "--sample-checked" && (family == "lattice" || family == "lattice-odd"))
    std::printf(" h=%u scales=%llu", result.stats.saved_scale_bits,
                static_cast<unsigned long long>(result.stats.integer_scales));
  if (mode == "--sample-band") {
    const auto &s = result.stats;
    std::printf(" light=%llu heavy=%llu inner=%llu outer=%llu rounds=%llu/%llu",
                static_cast<unsigned long long>(s.band_light), static_cast<unsigned long long>(s.band_heavy),
                static_cast<unsigned long long>(s.band_inner_merges),
                static_cast<unsigned long long>(s.band_outer_merges),
                static_cast<unsigned long long>(s.band_inner_rounds),
                static_cast<unsigned long long>(s.band_outer_rounds));
  }
  std::putchar('\n');
}

// The reference split with its divisions and wide cuts, without the
// input-order and FIFO certificates, and the counters of its phases.
void sample_mikan(const std::string &family) {
  const auto graph = paper_inputs::sample_graph(family);
  const auto reference = mikan::shortest_paths(graph, 0).sssp;
  if (!same(reference, mikan::detail::dense_from_sparse(graph, 0).sssp))
    throw std::runtime_error("warmup differs on " + family);
  const auto start = std::chrono::steady_clock::now();
  const auto result = mikan::detail::dense_from_sparse(graph, 0);
  const auto elapsed = std::chrono::steady_clock::now() - start;
  if (!same(reference, result.sssp)) throw std::runtime_error("timed answer differs on " + family);
  const auto &s = result.stats;
  const auto u = [](std::uint64_t x) { return static_cast<unsigned long long>(x); };
  std::printf("%s %.6f scales=%llu calls=%llu depth=%llu divisions=%llu retries=%llu heavy=%llu "
              "tolerated=%llu wide=%llu skipped=%llu middle=%llu small_light=%llu small_heavy=%llu "
              "rounds=%llu/%llu/%llu\n",
              family.c_str(), std::chrono::duration<double, std::milli>(elapsed).count(), u(s.integer_scales),
              u(s.recursion_calls), u(s.max_recursion_depth), u(s.batch_divisions), u(s.batch_retries),
              u(s.batch_heavy), u(s.batch_tolerated), u(s.batch_wide_cuts), u(s.batch_skipped),
              u(s.batch_middle_merges), u(s.band_light), u(s.band_heavy), u(s.band_inner_rounds),
              u(s.batch_middle_rounds), u(s.band_outer_rounds));
}

} // namespace

int main(int argc, char **argv) {
  if (argc == 3 && std::string(argv[1]) == "--sample-mikan") {
    sample_mikan(argv[2]);
    return 0;
  }
  const std::vector<std::string> modes{"--sample", "--sample-cpp", "--sample-band", "--sample-staged",
                                       "--sample-local", "--sample-checked"};
  if (argc == 3 && std::find(modes.begin(), modes.end(), argv[1]) != modes.end()) {
    sample_sparse(argv[2], argv[1]);
    return 0;
  }
  if (argc != 1) {
    std::fprintf(stderr, "usage: benchmark_verified_solver [--sample|--sample-cpp|--sample-mikan|--sample-band|--sample-staged|--sample-local|--sample-checked spoked|large|priced|cycle|dag|ordered|lattice|lattice-odd]\n");
    return 2;
  }
  compare("spoked chain", paper_inputs::spoked_chain(4'096));
  compare("spoked chain", paper_inputs::spoked_chain(16'384), 5);
  compare("priced random", paper_inputs::priced_random(20'000, 100'000, 1));
  compare("priced random", paper_inputs::priced_random(100'000, 500'000, 2), 5);
  const auto dag = paper_inputs::negative_dag(50'000, 200'000, 3);
  compare("negative DAG", dag);
  compare("DAG by tail", paper_inputs::by_tail(dag));
  compare("negative cycle", paper_inputs::with_cycle(20'000, 4));
  return 0;
}
