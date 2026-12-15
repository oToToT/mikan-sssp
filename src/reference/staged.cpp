#include "reference/staged.hpp"

#include <algorithm>
#include <stdexcept>

namespace mikan::detail {

// The cutoff grows with log(graph mass), independently of the word width.
unsigned StagedSplit::stage_cutoff(std::size_t volume) {
  const unsigned L = std::max(1U, bits(volume - 1));
  const auto quarter = (bits(L) - 1) / 4;
  return quarter ? (1U << (bits(quarter) - 1)) : 1;
}

StagedSplit::StagedSplit(const Graph &graph, SolverStats &statistics, unsigned test_cutoff,
                         Constructor chosen)
    : Scaling(graph, statistics),
      cutoff(test_cutoff ? test_cutoff : std::max(2U, stage_cutoff(mass.size() + 2 * graph.edges.size()))),
      local_first(chosen == Constructor::adaptive) {
  if (chosen != Constructor::staged && chosen != Constructor::adaptive)
    throw std::logic_error("not a staged constructor");
  shell_count = std::max(heavy_shell_factor, std::size_t{25} * bits(log_mass - 1)) * log_mass;
}

Labels StagedSplit::correct(const Vertices &vs, std::size_t d, unsigned depth) {
  return local_first ? adaptive(vs, d, depth, heavy_shell_factor * log_mass) : staged(vs, d, depth);
}

Shell StagedSplit::shell(const Ball &ball, std::size_t core, std::size_t pad) {
  Shell s;
  for (std::size_t j = 0; j < pad; ++j) s.pad.push_back(ball.points[j].second);
  s.core.assign(s.pad.begin(), s.pad.begin() + core);
  return s;
}

Search StagedSplit::light_shell(const Ball &b, std::size_t d, std::size_t total, Shell &out, std::size_t shells) const {
  std::size_t i = 0, size = 0;
  for (std::size_t j = 0; j <= shells; ++j) {
    const auto core = i, old = size;
    const auto radius = static_cast<Weight>(fraction(d, j, radius_divisor * shells));
    if (b.incomplete_at <= radius) return Search::unfinished;
    while (i < b.points.size() && b.points[i].first <= radius)
      size += mass[b.points[i++].second];
    const auto ratio = old ? total / old : 0;
    const unsigned digits = bit_lengths.empty() ? bits(ratio) : bit_lengths[ratio];
    if (j && size - old <= fraction(old, digits - 1, growth_divisor * log_mass)) {
      out = shell(b, core, i);
      return Search::light;
    }
    if (size >= (total + 7) / 8) return Search::heavy;
  }
  throw NoThinShell{};
}

Shell StagedSplit::heavy_shell(V center, int side, std::size_t region_id, std::size_t d,
                               std::size_t total) {
  const auto h = heavy_shell_factor * log_mass;
  auto b = ball(center, side, region_id, missing, static_cast<Weight>(d / (radius_divisor / 2)), total);
  std::size_t i = 0;
  while (i < b.points.size() && b.points[i].first <= static_cast<Weight>(d / radius_divisor)) ++i;
  for (std::size_t j = 1; j <= h; ++j) {
    const auto core = i;
    std::size_t added = 0;
    const auto radius = static_cast<Weight>(fraction(d, h + j, radius_divisor * h));
    while (i < b.points.size() && b.points[i].first <= radius)
      added += mass[b.points[i++].second];
    if (added <= total / h) return shell(b, core, i);
  }
  throw std::logic_error("missing heavy shell");
}

Cover StagedSplit::heavy_cover(const Vertices &vs, const Shell &out, const Shell &in, V center) {
  reserve_ban_marks();
  const auto core = ++ban_epoch, pad = ++ban_epoch;
  for (V v : out.core) banned[0][v] = core;
  for (V v : in.pad) banned[1][v] = pad;
  for (V v : in.core) banned[1][v] = core;
  Cover groups(3);
  groups[1].half = true;
  groups[1].center = center;
  for (V v : out.pad) {
    if (banned[1][v] != core) groups[0].vertices.push_back(v);
    if (banned[1][v] == core || banned[1][v] == pad) groups[1].vertices.push_back(v);
  }
  for (V v : vs) if (banned[0][v] != core) groups[2].vertices.push_back(v);
  return groups;
}

// Outgoing cores keep a short path suffix in their pad. Incoming cores keep its prefix.
Cover StagedSplit::split(const Vertices &vs, std::size_t d, std::size_t shells) {
  reserve_ban_marks();
  const auto r = region(vs), total = volume(vs), excluded = ++ban_epoch;
  std::array<Cover, 2> pads;
  std::array<std::size_t, 2> removed{};
  for (V center : vs) {
    if (banned[0][center] == excluded || banned[1][center] == excluded) continue;
    std::array<bool, 2> heavy{};
    bool accepted = false;
    for (std::size_t budget = 1; !accepted; budget = std::min(2 * budget, total)) {
      for (int side = 0; side < 2; ++side) {
        if (heavy[side]) continue;
        auto b = ball(center, side, r, excluded, static_cast<Weight>(d / radius_divisor), budget);
        Shell s;
        auto result = light_shell(b, d, total, s, shells);
        if (result == Search::heavy) heavy[side] = true;
        if (result != Search::light) continue;
        for (V v : s.core) banned[side][v] = excluded;
        removed[side] += volume(s.core);
        pads[side].push_back({std::move(s.pad), false});
        if (removed[side] >= (total + 3) / 4) {
          Vertices rest;
          for (V v : vs) if (banned[side][v] != excluded) rest.push_back(v);
          auto &cover = pads[side];
          cover.push_back({std::move(rest), false});
          if (side == 1) std::reverse(cover.begin(), cover.end());
          return std::move(cover);
        }
        accepted = true;
        break;
      }
      if (heavy[0] && heavy[1]) {
        auto out = heavy_shell(center, 0, r, d, total);
        auto in = heavy_shell(center, 1, r, d, total);
        return heavy_cover(vs, out, in, center);
      }
    }
  }
  throw std::logic_error("light cores cover too little mass");
}

// Residual nodes inherit one radius so their covers can be flattened.
// Only the recursive solves of the final leaves reduce d.
V StagedSplit::residual(Piece piece, std::size_t gap, std::size_t limit, Cover &leaves) {
  if (piece.vertices.empty()) return missing;
  if (volume(piece.vertices) <= limit) {
    leaves.push_back(std::move(piece));
    return missing;
  }
  if (piece.half) return piece.center;
  auto children = split(piece.vertices, 64 * gap, shell_count);
  for (auto &child : children) {
    V center = residual(std::move(child), gap, limit, leaves);
    if (center != missing) return center;
  }
  return missing;
}

// Filter a cached ambient ball by membership in the current remainder.
// The sorted records let a pair of cursors charge every failed shell to
// a newly scanned vertex, even when consecutive integer radii coincide.
Shell StagedSplit::choose_shell(const Ball &points, std::size_t start, std::size_t gap,
                                std::size_t divisor, std::size_t count, std::size_t total,
                                unsigned deficit, bool peeling) const {
  std::size_t pos = 0, weight = 0;
  const auto advance = [&](std::size_t radius) {
    while (pos < points.points.size() && static_cast<std::size_t>(points.points[pos].first) <= radius)
      weight += mass[points.points[pos++].second];
  };
  advance(start + (peeling ? gap / divisor : 0));
  if (peeling && weight < 1 + ((total - 1) >> deficit)) return {};
  for (std::size_t i = 1; i <= count; ++i) {
    auto end = pos, before = weight;
    // During peeling divisor >= 2, so count+i <= divisor*count.
    auto numerator = peeling ? count + i : i;
    advance(start + fraction(gap, numerator, divisor * count));
    auto allowed = peeling ? fraction(before, deficit, 48 * log_mass) : total / count;
    if (weight - before <= allowed) return shell(points, end, pos);
  }
  throw std::logic_error("staged shell exceeded its growth bound");
}

Labels StagedSplit::merge_cover(const Vertices &vs, Cover &cover, std::size_t d, unsigned depth,
                                std::size_t bound) {
  std::vector<Solved> children;
  for (auto &piece : cover) {
    if (piece.vertices.empty()) continue;
    auto values = potential(piece.vertices, piece.half ? d / 2 : d, depth + 1);
    children.push_back({std::move(piece.vertices), std::move(values)});
  }
  return merge(vs, children, bound);
}

Labels StagedSplit::staged(const Vertices &vs, std::size_t d, unsigned depth) {
  const auto gap = d / 32, total = volume(vs), limit = total >> cutoff;
  if (!outer_queue) {
    outer_queue.emplace(mass.size());
    prepare_deficits();
  }
  const auto trials = 100 * log_mass;
  std::vector<CenterBall> centers;
  for (;;) {
    Vertices active = vs;
    std::vector<Stage> stages;
    const auto live = region(vs);
    for (unsigned deficit = 4; deficit <= cutoff && !centers.empty(); deficit *= 2) {
      const auto divisor = deficit / 2;
      Stage stage{{}, {}, 64 * divisor * trials};
      for (auto it = centers.rbegin(); it != centers.rend(); ++it) {
        Ball filtered;
        for (auto record : it->records.points)
          if (member[record.second] == live) filtered.points.push_back(record);
        auto pad = choose_shell(filtered, 6 * gap, gap, divisor, trials, total, deficit, true);
        if (pad.core.empty()) continue;
        for (V v : pad.core) member[v] = 0;
        stage.pads[it->side].push_back({std::move(pad.pad)});
      }
      if (stage.pads[0].empty() && stage.pads[1].empty()) continue;
      stage.parent = std::move(active);
      active.clear();
      for (V v : stage.parent) if (member[v] == live) active.push_back(v);
      stages.push_back(std::move(stage));
    }
    Cover leaves;
    V center = residual({active}, gap, limit, leaves);
    if (center == missing) {
      ++stats.staged_frontiers;
      Labels values;
      if (!active.empty()) values = merge_cover(active, leaves, d, depth, 64 * shell_count);
      while (!stages.empty()) {
        Stage stage = std::move(stages.back());
        stages.pop_back();
        std::vector<Solved> children;
        auto solve_pad = [&](Piece &piece) {
          auto child = potential(piece.vertices, d, depth + 1);
          children.push_back({std::move(piece.vertices), std::move(child)});
        };
        for (auto &pad : stage.pads[0]) solve_pad(pad);
        if (!active.empty()) children.push_back({std::move(active), std::move(values)});
        for (auto it = stage.pads[1].rbegin(); it != stage.pads[1].rend(); ++it) solve_pad(*it);
        active = std::move(stage.parent);
        values = merge(active, children, stage.rounds);
      }
      return values;
    }
    const auto r = region(vs);
    std::array<Shell, 2> outer;
    bool restart = false;
    for (int side = 0; side < 2; ++side) {
      auto records = ball(center, side, r, missing, 8 * gap, total);
      std::size_t inner = 0;
      for (auto [key, v] : records.points) {
        if (static_cast<std::size_t>(key) > 7 * gap) break;
        inner += mass[v];
      }
      if (inner <= total / 4) {
        centers.push_back({side, std::move(records)});
        ++stats.staged_restarts;
        restart = true;
        break;
      }
      outer[side] = choose_shell(records, 7 * gap, gap, 1, 384 * log_mass, total, 0, false);
    }
    if (restart) continue;
    ++stats.staged_heavy;
    auto cover = heavy_cover(vs, outer[0], outer[1], center);
    return merge_cover(vs, cover, d, depth, 64 * 384 * log_mass);
  }
}

Labels StagedSplit::adaptive(const Vertices &vs, std::size_t d, unsigned depth, std::size_t light_limit) {
  Cover cover;
  try {
    cover = split(vs, d, light_limit);
  } catch (const NoThinShell &) {
    ++stats.staged_fallbacks;
    return staged(vs, d, depth);
  }
  // The heavy split always uses 384L shells, including tests which
  // deliberately shorten the light search to exercise the fallback.
  const auto bound = 2 * radius_divisor * std::max(light_limit, heavy_shell_factor * log_mass);
  return merge_cover(vs, cover, d, depth, bound);
}

} // namespace mikan::detail
