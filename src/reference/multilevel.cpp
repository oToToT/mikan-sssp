#include "reference/multilevel.hpp"

#include <algorithm>
#include <stdexcept>

namespace mikan::detail {

// Divides a piece of the residual with Mikan's split on the common grid,
// down to leaves below the limit. A cut made inside a padded piece counts
// only on the exact part of that piece. Appends the padded leaves, their
// exact parts and the bands in merge order. Individual restarts report
// the first large middle piece. Batched restarts keep it as a leaf.
V MultilevelSplit::divide(Piece piece, Vertices exact, std::size_t grid, Weight thickness, std::size_t limit,
                          unsigned level, BandPlan &flat) {
  if (piece.vertices.empty()) return missing;
  if ((batched && piece.half) || volume(piece.vertices) <= limit) {
    flat.order.push_back({false, flat.padded.size()});
    flat.padded.push_back(std::move(piece));
    flat.exact.push_back(std::move(exact));
    return missing;
  }
  if (piece.half) return piece.center;
  stats.deep_levels = std::max<std::uint64_t>(stats.deep_levels, level);
  // Every level keeps at most 7/8 of the mass, and (8/7)^6 > 2.
  if (level > 6 * division_bits() + 1)
    throw std::logic_error("the residual division is too deep");
  auto plan = level_split(piece.vertices, grid, thickness);
  if (!batched) {
    for (const auto &child : plan.padded)
      if (child.half && volume(child.vertices) > limit) return child.center;
  }
  const auto kept = renew(leaf_mark, leaf_epoch);
  for (V v : exact) leaf_mark[v] = kept;
  const auto cut_down = [&](Vertices &part) {
    part.erase(std::remove_if(part.begin(), part.end(),
                              [&](V v) { return leaf_mark[v] != kept; }),
               part.end());
  };
  for (auto &part : plan.exact) cut_down(part);
  for (auto &part : plan.bands) cut_down(part);
  for (auto [is_band, i] : plan.order) {
    if (is_band) {
      if (!plan.bands[i].empty())
        stats.deep_band_levels = std::max<std::uint64_t>(stats.deep_band_levels, level);
      flat.order.push_back({true, flat.bands.size()});
      flat.bands.push_back(std::move(plan.bands[i]));
      continue;
    }
    const V center = divide(std::move(plan.padded[i]), std::move(plan.exact[i]), grid, thickness,
                            limit, level + 1, flat);
    if (center != missing) return center;
  }
  return missing;
}

Labels MultilevelSplit::finish_wide(const Vertices &vs, std::size_t d, unsigned depth, WideCuts &cuts,
                                    Solved rest, std::size_t gap, std::size_t G, std::size_t blocks,
                                    std::size_t inner) {
  if (cuts[0].empty() && cuts[1].empty()) return std::move(rest.values);
  // Outward cores in the order of their cuts, the rest, and the inward
  // cores in reverse order. A band lies between its core and the rest.
  BandPlan plan;
  const auto add = [&](Cut &cut, bool outward) {
    const auto leaf = plan.padded.size(), band = plan.bands.size();
    if (!cut.band.empty()) ++stats.deep_wide_bands;
    plan.padded.push_back({std::move(cut.pad)});
    plan.exact.push_back(std::move(cut.core));
    plan.bands.push_back(std::move(cut.band));
    if (inner) {
      if (!plan.bands.back().empty() && plan.bands.back().size() < cut.outer.size())
        ++stats.batch_nested_peels;
      plan.outer.push_back(std::move(cut.outer));
    }
    if (outward) plan.order.push_back({false, leaf});
    plan.order.push_back({true, band});
    if (!outward) plan.order.push_back({false, leaf});
  };
  stats.deep_out_chains += cuts[0].size() > 1;
  stats.deep_in_chains += cuts[1].size() > 1;
  for (auto &cut : cuts[0]) add(cut, true);
  const auto rest_index = rest.vertices.empty() ? missing : plan.padded.size();
  if (rest_index != missing) {
    plan.order.push_back({false, rest_index});
    plan.padded.push_back({rest.vertices});
    plan.exact.push_back(rest.vertices);
  }
  for (auto it = cuts[1].rbegin(); it != cuts[1].rend(); ++it) add(*it, false);
  set_widths(plan, d, gap, G, blocks);
  if (inner) {
    plan.middle = 1 + static_cast<Weight>(fraction(gap, inner, 4 * G * blocks));
    plan.middle_bound = rounds(d, static_cast<std::size_t>(plan.middle));
  }
  return reconstruct(vs, plan, d, depth, rest_index, std::move(rest));
}

void MultilevelSplit::set_widths(BandPlan &plan, std::size_t d, std::size_t gap,
                                 std::size_t G, std::size_t blocks) {
  plan.skin = 1 + static_cast<Weight>(gap / (4 * G * blocks));
  plan.peel = 1 + static_cast<Weight>(gap / (4 * blocks));
  plan.inner_bound = rounds(d, static_cast<std::size_t>(plan.skin));
  plan.outer_bound = rounds(d, static_cast<std::size_t>(plan.peel));
}

} // namespace mikan::detail
