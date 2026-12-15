#pragma once

// The local split with a peel and its two merges (Constructor::band;
// paper/paper.tex, Sections 5.1, 5.2 and 5.4). The deep and the batched
// splits build on its cuts, plans and merges.

#include "reference/scaling.hpp"

#include <limits>

namespace mikan::detail {

// A grid with `inner` > 0 has three widths (two peels, Section 5.2): a skin of one
// shell, an inner peel of `inner` shells and an outer peel of G shells.
// Its growth test allows half as much as the test of a grid of two widths.
struct Grid {
  std::size_t G, N, H;
  bool capped;
  std::size_t inner;
};

// Ball masses at increasing radii, by a monotone cursor over sorted records.
struct Prefix {
  const Ball &ball;
  const Vertices &mass;
  std::size_t pos = 0, weight = 0;
  std::size_t at(Weight radius) {
    while (pos < ball.points.size() && ball.points[pos].first <= radius)
      weight += mass[ball.points[pos++].second];
    return weight;
  }
};

// The core is the ball through radius r, the pad the ball through the next
// radius, and the band the records with distance in (r - w, r + w]. A cut
// with three widths also has the outer peel, of the same form.
struct Cut { Vertices core, pad, band, outer; };

// Padded child i is solved recursively and contains exact leaf i. The outer
// merge uses the exact leaves and the bands in the order of the cut tree.
struct BandPlan {
  Cover padded;
  std::vector<Vertices> exact, bands;
  std::vector<std::pair<bool, std::size_t>> order; // (band?, index)
  std::size_t inner_bound = 0, outer_bound = 0;
  // What an ascent costs at least in the inner and in the outer merge: the
  // width of a shell plus one, and the width of a band plus one.
  Weight skin = 0, peel = 0;
  // Three widths (Section 5.1, the chain of merges): `bands` are the inner peels and `outer` the
  // outer peels, with the same indices. A middle merge on the union of the
  // outer peels, where an ascent costs at least `middle`, comes in between.
  std::vector<Vertices> outer;
  std::size_t middle_bound = 0;
  Weight middle = 0;
};

class BandSplit : public Scaling {
public:
  BandSplit(const Graph &graph, SolverStats &statistics);

protected:
  // Parameters of the simple split (paper/paper.tex, Section 5.4): the deficit scale L, the band width G
  // in shells, and the numbers N and H of blocks of 4G shells in the light and
  // in the thin heavy search. The light radii use S = 4GN shells up to d/64.
  std::size_t band_L = 0, band_G = 0, band_N = 0, band_H = 0;
  // A block may grow by the fraction deficit * G / band_unit of its start
  // mass, and a shell by half of that per shell. The unit is 12L.
  std::size_t band_unit = 0;
  // The least b >= 1 with 2^(8b) >= bits(V), and x = 2^b.
  std::size_t scale_b = 1, scale_x = 2;
  Vertices band_mark, band_rank, leaf_mark;
  std::size_t band_epoch = 0, leaf_epoch = 0;

  Labels correct(const Vertices &vs, std::size_t d, unsigned depth) override;
  void band_parameters(std::size_t L, std::size_t G, std::size_t b, std::size_t e);
  unsigned deficit(std::size_t total, std::size_t part) const;
  Grid band_grid() const { return {band_G, band_N, band_H, false, 0}; }

  static Cut cut_at(const Ball &b, const Prefix &core, const Prefix &pad, Weight r, Weight w);
  template <class Radius>
  Cut middle_cut(const Ball &b, Radius radius, std::size_t first, std::size_t total,
                 Weight w, Grid grid) const;
  Search band_light(const Ball &b, std::size_t d, std::size_t total, Cut &out,
                    Weight thickness, Grid grid, std::size_t *wide_end = nullptr) const;
  template <class Radius>
  Cut thin_cut(const Ball &b, Radius radius, Weight w, std::size_t total, Grid grid) const;
  Cut band_thin(V center, int side, std::size_t region_id, std::size_t d, std::size_t total,
                Weight thickness, Grid grid);

  BandPlan light_plan(const Vertices &vs, int side, std::size_t excluded,
                      std::vector<Cut> &cuts, Grid grid);
  BandPlan heavy_plan(const Vertices &vs, V center, Cut out, Cut in);
  BandPlan band_split(const Vertices &vs, std::size_t d, Grid grid,
                      Weight thickness = std::numeric_limits<Weight>::max());

  static Vertices ascending(const Labels &values);
  static Solved squeeze(const std::vector<std::pair<V, Weight>> &up);
  template <class Keep>
  static Solved restrict_to(const Solved &child, const Vertices &order, Keep keep);
  std::vector<Solved> hand_out(const Vertices &region, const Labels &values,
                               const std::vector<Vertices> &bands);
  Labels band(const Vertices &vs, std::size_t d, unsigned depth);
  Labels reconstruct(const Vertices &vs, BandPlan &plan, std::size_t d, unsigned depth,
                     std::size_t ready_index = missing, Solved ready = {});
  void check_partition(const BandPlan &plan, std::size_t size);

// A walk of positive length below 2d has fewer than 2d/width ascents of
// length at least `width` each.
static std::size_t rounds(std::size_t d, std::size_t width) { return (2 * d + width - 1) / width; }
};

// A light block pays for its outer peel. Test each middle skin, and
// on a wide grid also the inner peel. Four monotone cursors suffice.
// The wide scan can visit empty shells since G < 8 * surviving seed
// mass. On a single-peel grid each failed skin crosses a record.
template <class Radius>
Cut BandSplit::middle_cut(const Ball &b, Radius radius, std::size_t first, std::size_t total,
                          Weight w, Grid grid) const {
  const auto G = grid.G, g = grid.inner;
  Prefix below{b, mass}, core{b, mass}, pad{b, mass}, above{b, mass};
  for (auto i = first + G; i < first + 3 * G; ++i) {
    const auto r = radius(i);
    const auto u = core.at(r), next = pad.at(radius(i + 1));
    const auto du = deficit(total, u);
    if (next - u > fraction(u, du, 2 * band_unit)) continue;
    if (!g) return cut_at(b, core, pad, r, w);
    const auto low = below.at(radius(i - g)), high = above.at(radius(i + g));
    if (high - low > fraction(u, du * g, band_unit)) continue;
    auto cut = cut_at(b, core, pad, r, radius(g));
    for (auto [key, v] : b.points)
      if (r - w < key && key <= r + w) cut.outer.push_back(v);
    return cut;
  }
  throw std::logic_error("light block without a valid cut");
}

// A thin cut uses the first block gaining at most T/H. With two peels
// subdivide its middle half into G/(2g) disjoint intervals. The chosen
// interval contains the entire inner peel, and its middle half contains
// 2g candidate skins. Thus the skin gains at most T/(GH).
template <class Radius>
Cut BandSplit::thin_cut(const Ball &b, Radius radius, Weight w, std::size_t total, Grid grid) const {
  const auto G = grid.G, H = grid.H;
  Prefix end{b, mass};
  auto start = end.at(radius(0));
  for (std::size_t k = 0; k < H; ++k) {
    const auto z = end.at(radius(4 * G * (k + 1)));
    if (z - start <= total / H) {
      auto first = 4 * G * k + G;
      auto width = G, allowance = total / H;
      if (grid.inner) {
        width = grid.inner;
        if (G % (2 * width)) throw std::logic_error("invalid thin grid");
        const auto runs = G / (2 * width);
        allowance /= runs;
        Prefix cursor{b, mass};
        auto left = cursor.at(radius(first));
        for (std::size_t run = 0;; ++run) {
          if (run == runs) throw std::logic_error("missing inner thin interval");
          const auto right = cursor.at(radius(first + 4 * width));
          if (right - left <= allowance) break;
          left = right;
          first += 4 * width;
        }
        first += width;
      }
      Prefix core{b, mass}, pad{b, mass};
      for (auto i = first; i < first + 2 * width; ++i) {
        const auto r = radius(i);
        const auto u = core.at(r);
        if (pad.at(radius(i + 1)) - u > allowance / (2 * width)) continue;
        if (!grid.inner) return cut_at(b, core, pad, r, w);
        auto cut = cut_at(b, core, pad, r, radius(width) - radius(0));
        for (auto [key, v] : b.points)
          if (r - w < key && key <= r + w) cut.outer.push_back(v);
        return cut;
      }
      throw std::logic_error("thin block without a thin shell");
    }
    start = z;
  }
  throw std::logic_error("missing thin heavy block");
}

} // namespace mikan::detail
