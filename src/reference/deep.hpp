#pragma once

// The deep split (Constructor::deep), an earlier version (Appendix F of
// paper/paper.tex).
//
// Mikan pays its long merge for cuts that may gain one bit each. Here a call
// divides its piece on one grid of radii until every leaf holds at most the
// fraction 2^-deep_bits of the mass, and merges the whole division with one
// pair of Mikan's merges. A compact piece above that limit cannot be divided
// on the grid. Its center is stored and the call starts again: before the
// division, a wide band cut around every stored center removes what its ball
// still holds. A center that is heavy at radius 7D in both directions ends
// the call with a heavy split between 7D and 8D, where D = d/32.

#include "reference/multilevel.hpp"

namespace mikan::detail {

class DeepSplit : public MultilevelSplit {
public:
  // The test cutoff fixes the bits of the deep split.
  DeepSplit(const Graph &graph, SolverStats &statistics, unsigned test_cutoff = 0);

protected:
  // Parameters of the deep split: the residual is divided until its leaves hold
  // at most the fraction 2^-deep_bits of the mass, and a wide cut around a
  // stored center tests deep_N blocks. Zero bits select Mikan's split.
  unsigned deep_bits = 0;
  // A call below this mass uses Mikan's split: x^4, or 4^deep_bits in tests.
  std::size_t deep_floor = 0;
  std::size_t deep_N = 0;

  Labels correct(const Vertices &vs, std::size_t d, unsigned depth) override;
  BandPlan level_split(const Vertices &vs, std::size_t grid, Weight thickness) override;
  unsigned division_bits() const override { return deep_bits; }
  void deep_parameters(unsigned bits_gained, std::size_t minimum_mass);
  Cut wide_cut(const Ball &b, std::size_t gap, std::size_t total, std::size_t limit) const;
  Labels deep(const Vertices &vs, std::size_t d, unsigned depth);
};

} // namespace mikan::detail
