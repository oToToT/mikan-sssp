#include "reference/batch.hpp"

#include <algorithm>
#include <limits>
#include <stdexcept>

namespace mikan::detail {

BatchSplit::BatchSplit(const Graph &graph, SolverStats &statistics, Constructor chosen)
    : MultilevelSplit(graph, statistics, true), aligned(chosen == Constructor::aligned) {
  if (chosen != Constructor::batch && chosen != Constructor::aligned)
    throw std::logic_error("not a batched constructor");
  const std::size_t b = scale_b, x = scale_x, x2 = x * x, x4 = x2 * x2;
  // Exact searches pay an extra factor b per record. The two
  // variants use the same grids but balance at different depths.
  const auto depth_factor = 16 * b * (aligned ? 1 : b);
  unsigned e = 2;
  while ((depth_factor << (2 * e + 2)) <= band_L) ++e;
  batch_tau = 1U << e;
  batch_attempts = 3 * e + 1;
  // Local cuts share a remainder. Only the wide search caps growth.
  local_grid = {x2, 384 * band_L / b, 384 * (band_L / x2), false, 0};
  // A light wide cut has peels of x^3 and x^5 shells, and its test allows
  // half the growth.
  const auto G = x4 * x;
  wide_grid = {G, 2 * batch_tau + (e + 1) * (2 * band_unit / G), 0, true, x2 * x};
  ending_grid = {G, 0, 384 * (band_L / G), false, x2 * x};
}

Labels BatchSplit::correct(const Vertices &vs, std::size_t d, unsigned depth) {
  return batch(vs, d, depth);
}

BandPlan BatchSplit::level_split(const Vertices &vs, std::size_t grid, Weight thickness) {
  return shared_split(vs, grid, thickness);
}

// A chain in elimination order has the out-cuts on the left and the
// in-cuts on the right, in reverse order. A heavy ending can occur
// after either kind of cut. Its three leaves stay together.
BandPlan BatchSplit::around_remainder(WideCuts &cuts, BandPlan rest) {
  BandPlan plan;
  const auto insert = [&](Cut &cut, bool outward) {
    const auto i = plan.padded.size(), b = plan.bands.size();
    plan.padded.push_back({std::move(cut.pad)});
    plan.exact.push_back(std::move(cut.core));
    plan.bands.push_back(std::move(cut.band));
    if (outward) plan.order.emplace_back(false, i);
    plan.order.emplace_back(true, b);
    if (!outward) plan.order.emplace_back(false, i);
  };
  for (auto &cut : cuts[0]) insert(cut, true);
  for (auto [band, i] : rest.order)
    plan.order.emplace_back(band, i + (band ? plan.bands.size() : plan.padded.size()));
  for (auto &piece : rest.padded) plan.padded.push_back(std::move(piece));
  for (auto &part : rest.exact) plan.exact.push_back(std::move(part));
  for (auto &peel : rest.bands) plan.bands.push_back(std::move(peel));
  for (auto i = cuts[1].rbegin(); i != cuts[1].rend(); ++i) insert(*i, false);
  return plan;
}

// A division keeps every accepted core. Both searches run on the
// same remaining vertices, with the original mass as their reference.
// The growth test can then charge the excess to that child's credit.
BandPlan BatchSplit::shared_split(const Vertices &vs, std::size_t d, Weight thickness) {
  const auto total = volume(vs), live = region(vs);
  const auto gap = static_cast<Weight>(d / radius_divisor);
  auto remaining = total;
  WideCuts cuts;
  const auto finish = [&](V center) {
    Vertices rest;
    for (V v : vs) if (member[v] == live) rest.push_back(v);
    BandPlan end;
    if (center == missing) {
      ++stats.band_light;
      end.padded.push_back({rest});
      end.exact.push_back(std::move(rest));
      end.order.emplace_back(false, 0);
    } else {
      ++stats.band_heavy;
      auto out = band_thin(center, 0, live, d, remaining, thickness, local_grid);
      auto in = band_thin(center, 1, live, d, remaining, thickness, local_grid);
      end = heavy_plan(rest, center, std::move(out), std::move(in));
    }
    return around_remainder(cuts, std::move(end));
  };
  for (V center : vs) {
    if (member[center] != live) continue;
    bool accepted = false;
    for (auto budget = mass[center]; !accepted; budget = std::min(2 * budget, remaining)) {
      unsigned heavy = 0;
      for (int side = 0; side != 2; ++side) {
        const auto b = ball(center, side, live, missing, gap, budget);
        Cut cut;
        const auto result = band_light(b, d, total, cut, thickness, local_grid);
        if (result == Search::heavy) ++heavy;
        if (result != Search::light) continue;
        for (V v : cut.core) {
          member[v] = 0;
          remaining -= mass[v];
        }
        cuts[side].push_back(std::move(cut));
        if (total - remaining >= (total + 3) / 4) return finish(missing);
        accepted = true;
        break;
      }
      if (heavy == 2) return finish(center);
      if (!accepted && budget == remaining)
        throw std::logic_error("incomplete local search at full mass");
    }
  }
  throw std::logic_error("shared remainder exhausted its centers");
}

// Search the current remainder from the surviving exact vertices. Both
// directions get the same budget. If both certify a cut, take the smaller
// end mass, breaking ties outward. A heavy ending leaves both cuts unset.
std::optional<std::pair<int, Cut>> BatchSplit::seeded_cut(const Vertices &seeds, std::size_t live,
                                                          std::size_t total, std::size_t remaining,
                                                          std::size_t gap) {
  for (auto budget = volume(seeds);; budget = std::min(2 * budget, remaining)) {
    std::optional<std::pair<int, Cut>> best;
    auto best_mass = missing;
    unsigned heavy = 0;
    for (int side = 0; side < 2; ++side) {
      const auto b = ball_from(seeds.data(), seeds.size(), side, live, missing,
                               static_cast<Weight>(gap), budget);
      Cut cut;
      std::size_t end = 0;
      const auto result = band_light(b, radius_divisor * gap, total, cut,
                                     std::numeric_limits<Weight>::max(), wide_grid, &end);
      if (result == Search::heavy) ++heavy;
      if (result == Search::light && end < best_mass) {
        best_mass = end;
        best.emplace(side, std::move(cut));
      }
    }
    if (best || heavy == 2) return best;
    if (budget == remaining) throw std::logic_error("unfinished search at full mass");
  }
}

BandPlan BatchSplit::seeded_heavy(const Vertices &active, const Vertices &seeds, std::size_t live,
                                  std::size_t d, std::size_t gap) {
  const auto total = volume(active), S = 4 * ending_grid.G * ending_grid.H;
  const auto radius = [&](std::size_t i) {
    return static_cast<Weight>(gap + fraction(gap, i, S));
  };
  const auto w = static_cast<Weight>(gap / (4 * ending_grid.H));
  std::array<Cut, 2> thin;
  for (int side = 0; side < 2; ++side) {
    const auto b = ball_from(seeds.data(), seeds.size(), side, live, missing,
                             static_cast<Weight>(2 * gap), total);
    thin[side] = thin_cut(b, radius, w, total, ending_grid);
  }
  // The middle child gets d/2 even when the two shortest walks use
  // different seeds. Its center field is unused outside a division.
  auto plan = heavy_plan(active, missing, std::move(thin[0]), std::move(thin[1]));
  set_widths(plan, d, gap, ending_grid.G, ending_grid.H);
  if (ending_grid.inner) {
    plan.middle = 1 + static_cast<Weight>(fraction(gap, ending_grid.inner, S));
    plan.middle_bound = rounds(d, static_cast<std::size_t>(plan.middle));
  }
  return plan;
}

Labels BatchSplit::batch(const Vertices &vs, std::size_t d, unsigned depth) {
  const auto total = volume(vs);
  const bool small = bits(total) <= 2 * batch_tau;
  prepare_deficits();
  if (aligned) {
    // Use one queue throughout, including the small calls. In a heavy
    // ending each of the four walks costs at most 4D, so 16D <= d/2.
    if (!aligned_queue) aligned_queue.emplace(mass.size() / 4);
  } else if (!batch_queue) {
    batch_queue.emplace(mass.size() / 4);
  }
  const auto gap = d / 32;
  const auto thickness = static_cast<Weight>(gap / (4 * local_grid.N));
  if (small) {
    // The local grid works at depth parameter one. A compact leaf
    // halves the diameter, and every other leaf halves the mass.
    BandPlan flat;
    divide({vs}, vs, radius_divisor * gap, thickness, total / 2, 1, flat);
    set_widths(flat, d, gap, local_grid.G, local_grid.N);
    return reconstruct(vs, flat, d, depth);
  }
  const auto limit = total >> batch_tau;
  WideCuts cuts;
  Vertices active = vs;
  const auto finish = [&](BandPlan &plan) {
    Solved rest;
    if (!active.empty()) {
      rest.values = reconstruct(active, plan, d, depth);
      rest.vertices = std::move(active);
    }
    return finish_wide(vs, d, depth, cuts, std::move(rest), gap, wide_grid.G, wide_grid.N,
                       wide_grid.inner);
  };

  for (unsigned attempt = 0; attempt < batch_attempts; ++attempt) {
    ++stats.batch_divisions;
    const auto start = volume(active);
    BandPlan flat;
    divide({active}, active, radius_divisor * gap, thickness, limit, 1, flat);
    std::vector<std::pair<V, std::size_t>> selected;
    std::size_t owned = 0;
    for (V i = 0; i < flat.padded.size(); ++i) {
      const auto padded = volume(flat.padded[i].vertices);
      if (padded <= limit) continue;
      const auto exact = volume(flat.exact[i]);
      if (exact > padded / 2) {
        selected.emplace_back(i, exact);
        owned += exact;
      }
    }
    if (owned <= start / 2 || owned <= total / batch_tau) {
      if (owned) ++stats.batch_tolerated;
      set_widths(flat, d, gap, local_grid.G, local_grid.N);
      return finish(flat);
    }

    // The exact lists are disjoint. Recheck survival just before each
    // search. Only filter the entire remainder once per division.
    const auto live = region(active);
    auto remaining = start;
    const auto compact = [&] {
      active.erase(std::remove_if(active.begin(), active.end(),
                                  [&](V v) { return member[v] != live; }), active.end());
    };
    for (auto [i, exact] : selected) {
      Vertices seeds;
      for (V v : flat.exact[i]) if (member[v] == live) seeds.push_back(v);
      if (volume(seeds) <= exact / 2) {
        ++stats.batch_skipped;
        continue;
      }
      auto choice = seeded_cut(seeds, live, total, remaining, gap);
      if (!choice) {
        ++stats.batch_heavy;
        compact();
        auto plan = seeded_heavy(active, seeds, live, d, gap);
        return finish(plan);
      }
      ++stats.batch_wide_cuts;
      auto &[side, cut] = *choice;
      for (V v : cut.core) {
        member[v] = 0;
        remaining -= mass[v];
      }
      cuts[side].push_back(std::move(cut));
    }
    if (start - remaining <= start / 4)
      throw std::logic_error("batch removed too little mass");
    ++stats.batch_retries;
    compact();
  }
  throw std::logic_error("batched division exceeded the attempt bound");
}

} // namespace mikan::detail
