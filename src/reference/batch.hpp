#pragma once

// Batched restarts, separate peel widths and the wide cut of three widths
// (Section 7 of paper/paper.tex), the split of the reference entries.
// Constructor::batch uses exact searches with a van Emde Boas queue, and
// Constructor::aligned rounds the arrivals of every ball search.

#include "reference/multilevel.hpp"

#include <optional>

namespace mikan::detail {

class BatchSplit : public MultilevelSplit {
public:
  BatchSplit(const Graph &graph, SolverStats &statistics, Constructor chosen = Constructor::batch);

protected:
  const bool aligned;
  // The grids of the local cuts, of the wide cuts and of a heavy ending, the
  // depth parameter tau, and the number of divisions a call may try.
  Grid local_grid{}, wide_grid{}, ending_grid{};
  unsigned batch_tau = 0, batch_attempts = 0;

  Labels correct(const Vertices &vs, std::size_t d, unsigned depth) override;
  BandPlan level_split(const Vertices &vs, std::size_t grid, Weight thickness) override;
  unsigned division_bits() const override { return batch_tau; }
  static BandPlan around_remainder(WideCuts &cuts, BandPlan rest);
  BandPlan shared_split(const Vertices &vs, std::size_t d, Weight thickness);
  std::optional<std::pair<int, Cut>> seeded_cut(const Vertices &seeds, std::size_t live,
                                                std::size_t total, std::size_t remaining,
                                                std::size_t gap);
  BandPlan seeded_heavy(const Vertices &active, const Vertices &seeds, std::size_t live,
                        std::size_t d, std::size_t gap);
  Labels batch(const Vertices &vs, std::size_t d, unsigned depth);
};

} // namespace mikan::detail
