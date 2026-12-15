#pragma once

// The divisions shared by the deep split (individual restarts) and the
// batched split (batched restarts): a piece is divided level by level with the
// split of the subclass, and the wide cuts around stored centers are merged last.

#include "reference/band.hpp"

#include <array>

namespace mikan::detail {

// Outward and inward wide cuts, in the order they were made.
using WideCuts = std::array<std::vector<Cut>, 2>;

class MultilevelSplit : public BandSplit {
public:
  MultilevelSplit(const Graph &graph, SolverStats &statistics, bool batches)
      : BandSplit(graph, statistics), batched(batches) {}

protected:
  // Batched restarts keep a compact piece as a leaf of the division.
  // Individual restarts stop at its center.
  const bool batched;
  // One level of a division, and the bits that bound the depth of a division.
  virtual BandPlan level_split(const Vertices &vs, std::size_t grid, Weight thickness) = 0;
  virtual unsigned division_bits() const = 0;

  V divide(Piece piece, Vertices exact, std::size_t grid, Weight thickness, std::size_t limit,
           unsigned level, BandPlan &flat);
  Labels finish_wide(const Vertices &vs, std::size_t d, unsigned depth, WideCuts &cuts,
                     Solved rest, std::size_t gap, std::size_t G, std::size_t blocks,
                     std::size_t inner = 0);
  static void set_widths(BandPlan &plan, std::size_t d, std::size_t gap,
                         std::size_t G, std::size_t blocks);
};

} // namespace mikan::detail
