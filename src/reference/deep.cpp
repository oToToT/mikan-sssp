#include "reference/deep.hpp"

#include <stdexcept>

namespace mikan::detail {

DeepSplit::DeepSplit(const Graph &graph, SolverStats &statistics, unsigned test_cutoff)
    : MultilevelSplit(graph, statistics, false) {
  const std::size_t b = scale_b, x2 = scale_x * scale_x, x4 = x2 * x2;
  // The deep split pays for its restarts only with t >= 4 bits such that
  // 2^t t^2 b <= x^2. No graph that fits in a computer reaches b = 6.
  unsigned t = test_cutoff;
  if (!t) {
    for (unsigned u = 4; u <= 2 * b; u *= 2) {
      if ((x2 >> u) < b * u * u) break;
      t = u;
    }
  }
  deep_parameters(t, test_cutoff ? std::size_t{1} << (2 * test_cutoff) : x4);
}

Labels DeepSplit::correct(const Vertices &vs, std::size_t d, unsigned depth) {
  return deep(vs, d, depth);
}

BandPlan DeepSplit::level_split(const Vertices &vs, std::size_t grid, Weight thickness) {
  return band_split(vs, grid, band_grid(), thickness);
}

void DeepSplit::deep_parameters(unsigned bits_gained, std::size_t minimum_mass) {
  deep_bits = bits_gained;
  deep_floor = minimum_mass;
  deep_N = bits_gained + bits(bits_gained) * (band_unit / band_G) + 1;
}

// A wide cut in the records of a stored ball that are still present: deep_N
// blocks of 4G shells between 6D and 7D. The ball holds at most a quarter of
// the mass at 7D and more than the limit at 6D, so a block is light before
// the deficits run out. No cut is made when the ball is below the limit.
Cut DeepSplit::wide_cut(const Ball &b, std::size_t gap, std::size_t total, std::size_t limit) const {
  const auto G = band_G, S = 4 * band_G * deep_N;
  const auto radius = [&](std::size_t i) {
    return static_cast<Weight>(6 * gap + fraction(gap, i, S));
  };
  Prefix end{b, mass};
  auto start = end.at(radius(0));
  if (start <= limit) return {};
  for (std::size_t k = 0; k < deep_N; ++k) {
    const auto z = end.at(radius(4 * G * (k + 1)));
    if (z - start <= fraction(start, deficit(total, z) * G, band_unit))
      return middle_cut(b, radius, 4 * G * k, total, static_cast<Weight>(fraction(gap, G, S)), band_grid());
    start = z;
  }
  throw std::logic_error("wide search exceeded its block count");
}

Labels DeepSplit::deep(const Vertices &vs, std::size_t d, unsigned depth) {
  if (!deep_bits) return band(vs, d, depth);
  const auto total = volume(vs);
  if (total < deep_floor) return band(vs, d, depth);
  prepare_deficits();
  if (!outer_queue) outer_queue.emplace(mass.size());
  const auto G = band_G, gap = d / (radius_divisor / 2), limit = total >> deep_bits;
  std::vector<CenterBall> centers;
  for (;;) {
    const auto live = region(vs);
    std::array<std::vector<Cut>, 2> cuts;
    for (auto it = centers.rbegin(); it != centers.rend(); ++it) {
      Ball present;
      for (auto record : it->records.points)
        if (member[record.second] == live) present.points.push_back(record);
      auto cut = wide_cut(present, gap, total, limit);
      if (cut.core.empty()) continue;
      ++stats.deep_wide_cuts;
      for (V v : cut.core) member[v] = 0;
      cuts[it->side].push_back(std::move(cut));
    }
    Vertices active;
    for (V v : vs) if (member[v] == live) active.push_back(v);
    // Light radii up to D and thin heavy radii between D and 2D, with the
    // band width of the finer of the two grids.
    const auto grid = radius_divisor * gap, fine = radius_divisor * 4 * G * std::max(band_N, band_H);
    const auto thickness = static_cast<Weight>(fraction(grid, G, fine));
    BandPlan flat;
    const V center = divide({active}, active, grid, thickness, limit, 1, flat);
    if (center == missing) {
      ++stats.deep_frontiers;
      Solved rest;
      if (!active.empty()) {
        flat.skin = 1 + static_cast<Weight>(fraction(grid, 1, fine));
        flat.peel = 1 + thickness;
        flat.inner_bound = rounds(d, static_cast<std::size_t>(flat.skin));
        flat.outer_bound = rounds(d, static_cast<std::size_t>(flat.peel));
        auto values = reconstruct(active, flat, d, depth);
        rest = {std::move(active), std::move(values)};
      }
      return finish_wide(vs, d, depth, cuts, std::move(rest), gap, G, deep_N);
    }
    // A compact piece above the limit. Its center is stored on a side whose
    // ball of radius 7D holds at most a quarter of the mass.
    const auto r = region(vs);
    std::array<Ball, 2> around;
    bool stored = false;
    for (int side = 0; side < 2 && !stored; ++side) {
      around[side] = ball(center, side, r, missing, static_cast<Weight>(8 * gap), total);
      Prefix inner{around[side], mass};
      if (inner.at(static_cast<Weight>(7 * gap)) > total / 4) continue;
      centers.push_back({side, std::move(around[side])});
      ++stats.deep_restarts;
      stored = true;
      // The compact pieces of the stored centers are disjoint and above the limit.
      if (centers.size() > total / (limit + 1))
        throw std::logic_error("more stored centers than compact pieces fit");
    }
    if (stored) continue;
    ++stats.deep_heavy;
    const auto S = 4 * G * band_H;
    const auto radius = [&](std::size_t i) {
      return static_cast<Weight>(7 * gap + fraction(gap, i, S));
    };
    const auto w = static_cast<Weight>(fraction(gap, G, S));
    auto out = thin_cut(around[0], radius, w, total, band_grid());
    auto in = thin_cut(around[1], radius, w, total, band_grid());
    auto plan = heavy_plan(vs, center, std::move(out), std::move(in));
    plan.skin = 1 + static_cast<Weight>(fraction(gap, 1, S));
    plan.peel = 1 + w;
    plan.inner_bound = rounds(d, static_cast<std::size_t>(plan.skin));
    plan.outer_bound = rounds(d, static_cast<std::size_t>(plan.peel));
    return reconstruct(vs, plan, d, depth);
  }
}

} // namespace mikan::detail
