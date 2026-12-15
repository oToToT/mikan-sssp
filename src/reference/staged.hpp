#pragma once

// The staged split alone (Constructor::staged), and the short local split with
// the staged split as its fallback (Constructor::adaptive).

#include "reference/scaling.hpp"

namespace mikan::detail {

// The short local split found no thin shell within its probe.
struct NoThinShell {};
// The records of a ball through two consecutive radii.
struct Shell { Vertices core, pad; };
// A stage of the staged split: the vertices before it, the pads it peeled on
// each side, and the rounds of its merge.
struct Stage {
  Vertices parent;
  std::array<Cover, 2> pads;
  std::size_t rounds;
};

class StagedSplit : public Scaling {
public:
  // The test cutoff fixes the exponent of the staged split.
  StagedSplit(const Graph &graph, SolverStats &statistics, unsigned test_cutoff,
              Constructor chosen = Constructor::staged);

protected:
  static constexpr std::size_t growth_divisor = 24;
  static constexpr std::size_t heavy_shell_factor = 384;
  unsigned cutoff;
  bool local_first;
  std::size_t shell_count;

  Labels correct(const Vertices &vs, std::size_t d, unsigned depth) override;
  static unsigned stage_cutoff(std::size_t volume);
  static Shell shell(const Ball &ball, std::size_t core, std::size_t pad);
  Search light_shell(const Ball &b, std::size_t d, std::size_t total, Shell &out, std::size_t shells) const;
  Shell heavy_shell(V center, int side, std::size_t region_id, std::size_t d,
                    std::size_t total);
  Cover heavy_cover(const Vertices &vs, const Shell &out, const Shell &in, V center);
  Cover split(const Vertices &vs, std::size_t d, std::size_t shells);
  V residual(Piece piece, std::size_t gap, std::size_t limit, Cover &leaves);
  Shell choose_shell(const Ball &points, std::size_t start, std::size_t gap,
                     std::size_t divisor, std::size_t count, std::size_t total,
                     unsigned deficit, bool peeling) const;
  Labels merge_cover(const Vertices &vs, Cover &cover, std::size_t d, unsigned depth,
                     std::size_t bound);
  Labels staged(const Vertices &vs, std::size_t d, unsigned depth);
  Labels adaptive(const Vertices &vs, std::size_t d, unsigned depth, std::size_t light_limit);
};

} // namespace mikan::detail
