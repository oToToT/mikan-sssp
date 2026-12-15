#include "reference/band.hpp"

#include <algorithm>
#include <limits>
#include <stdexcept>

namespace mikan::detail {

BandSplit::BandSplit(const Graph &graph, SolverStats &statistics)
    : Scaling(graph, statistics), band_mark(mass.size()), band_rank(mass.size()),
      leaf_mark(mass.size()) {
  // The least b >= 1 with 2^(8b) >= bits(V), then x = 2^b, L = x^8 >= lg V,
  // G = 16x^2 and e = 7b. Below 2^256 mass this is b = 1 and L = 256.
  const unsigned lg = bits(volume(g.order));
  while ((std::size_t{1} << (8 * scale_b)) < lg) ++scale_b;
  scale_x = std::size_t{1} << scale_b;
  const std::size_t x2 = scale_x * scale_x, x4 = x2 * x2;
  band_parameters(x4 * x4, 16 * x2, scale_b, 7 * scale_b);
}

Labels BandSplit::correct(const Vertices &vs, std::size_t d, unsigned depth) {
  return band(vs, d, depth);
}

void BandSplit::band_parameters(std::size_t L, std::size_t G, std::size_t b, std::size_t e) {
  band_L = L;
  band_G = G;
  band_unit = 12 * L;
  band_N = 1 + L / b + (std::size_t{1} << e) + e * (band_unit / G);
  band_H = (32 * band_unit + G - 1) / G;
}

unsigned BandSplit::deficit(std::size_t total, std::size_t part) const {
  const auto ratio = total / part;
  return (bit_lengths.empty() ? bits(ratio) : bit_lengths[ratio]) - 1;
}

Cut BandSplit::cut_at(const Ball &b, const Prefix &core, const Prefix &pad, Weight r, Weight w) {
  Cut cut;
  for (std::size_t j = 0; j < pad.pos; ++j) cut.pad.push_back(b.points[j].second);
  cut.core.assign(cut.pad.begin(), cut.pad.begin() + core.pos);
  for (auto [key, v] : b.points)
    if (r - w < key && key <= r + w) cut.band.push_back(v);
  return cut;
}

// One direction at one center, radii r_i = floor(d i / (64 S)). Blocks of 4G
// shells are tested at their ends: heavy, light, or failed. A failed block
// contains a new record, so the scan is linear in the records. The band
// reaches G shells to each side of the cut, or less if `thickness` says so.
Search BandSplit::band_light(const Ball &b, std::size_t d, std::size_t total, Cut &out,
                             Weight thickness, Grid grid, std::size_t *wide_end) const {
  const auto G = grid.G, S = 4 * G * grid.N;
  const auto unit = grid.inner ? 2 * band_unit : band_unit;
  const auto radius = [&](std::size_t i) {
    return static_cast<Weight>(fraction(d, i, radius_divisor * S));
  };
  Prefix end{b, mass};
  auto start = end.at(radius(0));
  for (std::size_t k = 0; k < grid.N; ++k) {
    const auto last = radius(4 * G * (k + 1));
    if (b.incomplete_at <= last) return Search::unfinished;
    const auto z = end.at(last);
    if (wide_end ? z > total / 4 : z >= (total + 7) / 8) return Search::heavy;
    if ((!grid.capped || z - start <= start) &&
        z - start <= fraction(start, deficit(total, z) * G, unit)) {
      const auto w = static_cast<Weight>(fraction(d, G, radius_divisor * S));
      if (wide_end) *wide_end = z;
      out = middle_cut(b, radius, 4 * G * k, total, std::min(w, thickness), grid);
      return Search::light;
    }
    start = z;
  }
  throw std::logic_error("band search exceeded its block count");
}

// The thin heavy cut of Mikan, between the radii d/64 and d/32.
Cut BandSplit::band_thin(V center, int side, std::size_t region_id, std::size_t d, std::size_t total,
                         Weight thickness, Grid grid) {
  const auto S = 4 * grid.G * grid.H;
  const auto b = ball(center, side, region_id, missing,
                      static_cast<Weight>(d / (radius_divisor / 2)), total);
  const auto w = static_cast<Weight>(fraction(d, grid.G, radius_divisor * S));
  return thin_cut(b, [&](std::size_t i) {
    return static_cast<Weight>(fraction(d, S + i, radius_divisor * S));
  }, std::min(w, thickness), total, grid);
}

BandPlan BandSplit::light_plan(const Vertices &vs, int side, std::size_t excluded,
                               std::vector<Cut> &cuts, Grid grid) {
  BandPlan plan;
  Vertices rest;
  for (V v : vs) if (banned[side][v] != excluded) rest.push_back(v);
  const auto k = cuts.size();
  for (std::size_t i = 0; i < k; ++i) {
    plan.padded.push_back({std::move(cuts[i].pad)});
    plan.exact.push_back(std::move(cuts[i].core));
    plan.bands.push_back(std::move(cuts[i].band));
    plan.order.push_back({false, i});
    plan.order.push_back({true, i});
  }
  plan.padded.push_back({rest});
  plan.exact.push_back(std::move(rest));
  plan.order.push_back({false, k});
  // An inward core is the high side of its cut: the order is reversed.
  if (side == 1) {
    std::reverse(plan.padded.begin(), plan.padded.end());
    std::reverse(plan.exact.begin(), plan.exact.end());
    std::reverse(plan.order.begin(), plan.order.end());
    for (auto &[is_band, i] : plan.order)
      if (!is_band) i = k - i;
  }
  plan.inner_bound = 2 * radius_divisor * 4 * grid.G * grid.N;
  plan.outer_bound = 2 * radius_divisor * 4 * grid.N;
  return plan;
}

// Both directions are heavy: thin cuts O and I around the center in the whole
// piece. The inward cut is exact only inside O. The caller sets the bounds.
BandPlan BandSplit::heavy_plan(const Vertices &vs, V center, Cut out, Cut in) {
  reserve_ban_marks();
  const auto core = ++ban_epoch, pad = ++ban_epoch;
  for (V v : out.core) banned[0][v] = core;
  for (V v : in.pad) banned[1][v] = pad;
  for (V v : in.core) banned[1][v] = core;
  BandPlan plan;
  plan.padded.resize(3);
  plan.exact.resize(3);
  plan.padded[1].half = true;
  plan.padded[1].center = center;
  for (V v : out.pad) {
    if (banned[1][v] != core) plan.padded[0].vertices.push_back(v);
    if (banned[1][v] == core || banned[1][v] == pad) plan.padded[1].vertices.push_back(v);
  }
  for (V v : out.core) plan.exact[banned[1][v] == core ? 1 : 0].push_back(v);
  for (V v : vs) if (banned[0][v] != core) plan.padded[2].vertices.push_back(v);
  plan.exact[2] = plan.padded[2].vertices;
  Vertices inward;
  for (V v : in.band) if (banned[0][v] == core) inward.push_back(v);
  plan.bands.push_back(std::move(inward));
  plan.bands.push_back(std::move(out.band));
  if (!in.outer.empty() || !out.outer.empty()) {
    plan.outer.resize(2);
    for (V v : in.outer) if (banned[0][v] == core) plan.outer[0].push_back(v);
    plan.outer[1] = std::move(out.outer);
  }
  plan.order = {{false, 0}, {true, 0}, {false, 1}, {true, 1}, {false, 2}};
  return plan;
}

// The local split of the companion paper with the band search: centers in
// vertex order outside both sets of removed cores, doubling budgets, out and
// in alternately, until one side has removed a quarter of the mass.
BandPlan BandSplit::band_split(const Vertices &vs, std::size_t d, Grid grid,
                               Weight thickness) {
  reserve_ban_marks();
  const auto r = region(vs), total = volume(vs), excluded = ++ban_epoch;
  const auto cap = static_cast<Weight>(d / radius_divisor);
  std::array<std::vector<Cut>, 2> cuts;
  std::array<std::size_t, 2> removed{};
  for (V center : vs) {
    if (banned[0][center] == excluded || banned[1][center] == excluded) continue;
    std::array<bool, 2> heavy{};
    bool accepted = false;
    // As in band_early, a local decision prefers the outward side.
    // Only seeded_cut compares the end masses of both directions.
    for (std::size_t budget = mass[center]; !accepted;
         budget = std::min(2 * budget, total)) {
      for (int side = 0; side < 2; ++side) {
        if (heavy[side]) continue;
        auto b = ball(center, side, r, excluded, cap, budget);
        Cut cut;
        auto result = band_light(b, d, total, cut, thickness, grid);
        if (result == Search::heavy) heavy[side] = true;
        if (result != Search::light) continue;
        for (V v : cut.core) banned[side][v] = excluded;
        removed[side] += volume(cut.core);
        cuts[side].push_back(std::move(cut));
        if (removed[side] >= (total + 3) / 4) {
          ++stats.band_light;
          auto plan = light_plan(vs, side, excluded, cuts[side], grid);
          const auto S = radius_divisor * 4 * grid.G * grid.N;
          plan.skin = 1 + static_cast<Weight>(fraction(d, 1, S));
          plan.peel = 1 + std::min(static_cast<Weight>(fraction(d, grid.G, S)), thickness);
          return plan;
        }
        accepted = true;
        break;
      }
      if (heavy[0] && heavy[1]) {
        ++stats.band_heavy;
        auto out = band_thin(center, 0, r, d, total, thickness, grid);
        auto in = band_thin(center, 1, r, d, total, thickness, grid);
        auto plan = heavy_plan(vs, center, std::move(out), std::move(in));
        const auto S = 4 * grid.G * grid.H;
        plan.inner_bound = 2 * radius_divisor * S;
        plan.outer_bound = 2 * radius_divisor * S / grid.G;
        plan.skin = 1 + static_cast<Weight>(fraction(d, 1, radius_divisor * S));
        plan.peel = 1 + std::min(static_cast<Weight>(fraction(d, grid.G, radius_divisor * S)), thickness);
        return plan;
      }
    }
  }
  throw std::logic_error("light cores cover too little mass");
}

// Indices of nonpositive integer values in ascending order, in time linear
// in their number and range (at most twice the size of the piece).
Vertices BandSplit::ascending(const Labels &values) {
  Weight low = 0, high = 0;
  for (auto x : values) {
    low = std::min(low, x);
    high = std::max(high, x);
  }
  std::vector<std::size_t> start(static_cast<std::size_t>(high - low) + 2);
  for (auto x : values) ++start[static_cast<std::size_t>(x - low) + 1];
  for (std::size_t i = 1; i < start.size(); ++i) start[i] += start[i - 1];
  Vertices order(values.size());
  for (V j = 0; j < values.size(); ++j) order[start[static_cast<std::size_t>(values[j] - low)]++] = j;
  return order;
}

// Restricting a price to a part keeps it feasible on the part. Replacing
// every gap above 2 by 2 keeps it feasible, since costs are at least -2, and
// puts it into [-2|part|, 0], the range the merge expects of a piece.
Solved BandSplit::squeeze(const std::vector<std::pair<V, Weight>> &up) {
  Solved out;
  out.vertices.resize(up.size());
  out.values.resize(up.size());
  Weight value = 0;
  for (std::size_t j = up.size(); j-- > 0;) {
    if (j + 1 < up.size()) value -= std::min<Weight>(2, up[j + 1].second - up[j].second);
    out.vertices[j] = up[j].first;
    out.values[j] = value;
  }
  return out;
}

template <class Keep>
Solved BandSplit::restrict_to(const Solved &child, const Vertices &order, Keep keep) {
  std::vector<std::pair<V, Weight>> kept;
  for (V j : order)
    if (keep(child.vertices[j])) kept.emplace_back(child.vertices[j], child.values[j]);
  return squeeze(kept);
}

// Cut a price on `region` down to each of the bands, which lie in it. The
// region is ranked by its price once, and every band takes its vertices in
// that order.
std::vector<Solved> BandSplit::hand_out(const Vertices &region, const Labels &values,
                                        const std::vector<Vertices> &bands) {
  const auto up = ascending(values);
  for (V j = 0; j < up.size(); ++j) band_rank[region[up[j]]] = j;
  std::vector<std::size_t> start(region.size() + 1);
  for (const auto &b : bands) for (V v : b) ++start[band_rank[v] + 1];
  for (std::size_t j = 1; j < start.size(); ++j) start[j] += start[j - 1];
  std::vector<std::pair<std::size_t, V>> members(start.back());
  for (std::size_t j = 0; j < bands.size(); ++j)
    for (V v : bands[j]) members[start[band_rank[v]]++] = {j, v};
  std::vector<std::vector<std::pair<V, Weight>>> lists(bands.size());
  for (auto [j, v] : members) lists[j].emplace_back(v, values[up[band_rank[v]]]);
  std::vector<Solved> out(bands.size());
  for (std::size_t j = 0; j < lists.size(); ++j) out[j] = squeeze(lists[j]);
  return out;
}

Labels BandSplit::band(const Vertices &vs, std::size_t d, unsigned depth) {
  prepare_deficits();
  // Floor the grid length once, before interpolating its radii.
  auto plan = band_split(vs, d - d % radius_divisor, band_grid());
  plan.inner_bound = rounds(d, static_cast<std::size_t>(plan.skin));
  plan.outer_bound = rounds(d, static_cast<std::size_t>(plan.peel));
  return reconstruct(vs, plan, d, depth);
}

// The two merges of Mikan on a plan. The padded pieces are solved
// recursively, except piece `ready_index`, whose price is already known.
Labels BandSplit::reconstruct(const Vertices &vs, BandPlan &plan, std::size_t d, unsigned depth,
                              std::size_t ready_index, Solved ready) {
  const auto count = plan.padded.size();
  std::vector<Solved> kids(count);
  std::vector<Vertices> sorted(count);
  for (std::size_t i = 0; i < count; ++i) {
    auto &piece = plan.padded[i];
    if (piece.vertices.empty()) continue;
    if (i == ready_index) {
      kids[i] = std::move(ready);
    } else {
      auto values = potential(piece.vertices, piece.half ? d / 2 : d, depth + 1);
      kids[i] = {std::move(piece.vertices), std::move(values)};
    }
    sorted[i] = ascending(kids[i].values);
  }
  // Inner merge: the union U of the bands, from the padded children cut down to U.
  const auto in_band = renew(band_mark, band_epoch);
  for (const auto &b : plan.bands) for (V v : b) band_mark[v] = in_band;
  Vertices region_u;
  for (V v : vs) if (band_mark[v] == in_band) region_u.push_back(v);
  std::vector<Solved> pieces, banded(plan.bands.size());
  if (!region_u.empty()) {
    for (std::size_t i = 0; i < count; ++i) {
      if (kids[i].vertices.empty()) continue;
      auto piece = restrict_to(kids[i], sorted[i], [&](V v) { return band_mark[v] == in_band; });
      if (!piece.vertices.empty()) pieces.push_back(std::move(piece));
    }
    ++stats.band_inner_merges;
    const auto inner = merge(region_u, pieces, plan.inner_bound, plan.skin);
    stats.band_inner_rounds = std::max<std::uint64_t>(stats.band_inner_rounds, merge_rounds);
    pieces.clear();
    banded = hand_out(region_u, inner, plan.bands);
  }
  // Middle merge of a plan with three widths: the union of the outer peels,
  // from the exact leaves cut down to it and the solved inner peels, in the
  // order of the cut tree. Every inner peel lies in its outer peel.
  if (!plan.outer.empty()) {
    const auto in_outer = renew(band_mark, band_epoch);
    for (const auto &b : plan.outer) for (V v : b) band_mark[v] = in_outer;
    Vertices region_g;
    for (V v : vs) if (band_mark[v] == in_outer) region_g.push_back(v);
    if (!region_g.empty()) {
      for (auto [is_band, i] : plan.order) {
        if (is_band) {
          if (!banded[i].vertices.empty()) pieces.push_back(std::move(banded[i]));
          continue;
        }
        if (plan.exact[i].empty()) continue;
        const auto leaf = renew(leaf_mark, leaf_epoch);
        for (V v : plan.exact[i]) leaf_mark[v] = leaf;
        auto piece = restrict_to(kids[i], sorted[i], [&](V v) {
          return leaf_mark[v] == leaf && band_mark[v] == in_outer;
        });
        if (!piece.vertices.empty()) pieces.push_back(std::move(piece));
      }
      ++stats.batch_middle_merges;
      const auto middle = merge(region_g, pieces, plan.middle_bound, plan.middle);
      stats.batch_middle_rounds = std::max<std::uint64_t>(stats.batch_middle_rounds, merge_rounds);
      pieces.clear();
      banded = hand_out(region_g, middle, plan.outer);
    } else {
      banded.assign(plan.outer.size(), {});
    }
  }
  if (self_checks) check_partition(plan, vs.size());
  // Outer merge: exact leaves and (outer) bands in the order of the cut tree.
  for (auto [is_band, i] : plan.order) {
    if (is_band) {
      if (!banded[i].vertices.empty()) pieces.push_back(std::move(banded[i]));
      continue;
    }
    if (plan.exact[i].empty()) continue;
    const auto leaf = renew(leaf_mark, leaf_epoch);
    for (V v : plan.exact[i]) leaf_mark[v] = leaf;
    auto piece = restrict_to(kids[i], sorted[i], [&](V v) { return leaf_mark[v] == leaf; });
    if (piece.vertices.size() != plan.exact[i].size())
      throw std::logic_error("exact leaf outside its padded child");
    pieces.push_back(std::move(piece));
  }
  ++stats.band_outer_merges;
  auto labels = merge(vs, pieces, plan.outer_bound, plan.peel);
  stats.band_outer_rounds = std::max<std::uint64_t>(stats.band_outer_rounds, merge_rounds);
  return labels;
}

// Self check: the exact leaves partition the piece, so the outer merge has
// one copy of every vertex besides the bands.
void BandSplit::check_partition(const BandPlan &plan, std::size_t size) {
  const auto all = renew(leaf_mark, leaf_epoch);
  std::size_t covered = 0;
  for (const auto &leaf : plan.exact)
    for (V v : leaf) {
      if (leaf_mark[v] == all) throw std::logic_error("exact leaves overlap");
      leaf_mark[v] = all;
      ++covered;
    }
  if (covered != size) throw std::logic_error("exact leaves miss a vertex");
}

} // namespace mikan::detail
