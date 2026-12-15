#pragma once

// Types and checked arithmetic shared by the modules of the reference solver.

#include "mikan/mikan.hpp"

#include <algorithm>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

namespace mikan::detail {

using V = Vertex;
using Vertices = std::vector<V>;
using Labels = std::vector<Weight>;
using Adjacency = std::vector<std::vector<std::pair<V, EdgeId>>>;
using HeapEntry = std::pair<Weight, V>;
constexpr V missing = std::numeric_limits<V>::max();

inline unsigned bits(std::uint64_t x) {
  unsigned n = 0;
  while (x) {
    ++n;
    x >>= 1;
  }
  return n;
}

#if !defined(__SIZEOF_INT128__)
#error "The Mikan reference solver requires compiler support for signed 128-bit integers."
#endif

using Wide = __int128_t;
constexpr unsigned wide_sign_bit = 127;
static_assert((Wide{-3} >> 1) == -2, "scaling needs arithmetic right shift");

inline Wide add_wide(Wide a, Wide b) {
  Wide result;
  if (__builtin_add_overflow(a, b, &result))
    throw std::range_error("reference intermediate exceeds signed 128-bit range");
  return result;
}

inline Wide subtract_wide(Wide a, Wide b) {
  Wide result;
  if (__builtin_sub_overflow(a, b, &result))
    throw std::range_error("reference intermediate exceeds signed 128-bit range");
  return result;
}

inline Wide scale_up(Wide value, unsigned count) {
  Wide result;
  if (count >= wide_sign_bit ||
      __builtin_mul_overflow(value, Wide{1} << count, &result))
    throw std::range_error("reference intermediate exceeds signed 128-bit range");
  return result;
}

inline Wide floor_shift(Wide value, unsigned count) {
  // Preserve floor division even when the scale count is wider than the type.
  return value >> std::min(count, wide_sign_bit);
}

// Greatest value at most value with the specified low bits.
inline Wide round_down_residue(Wide value, std::uint64_t residue, std::uint64_t mask) {
  const auto excess = (static_cast<std::uint64_t>(value) - residue) & mask;
  return subtract_wide(value, excess);
}

inline Weight narrow_distance(Wide value) {
  if (value < INT64_MIN || value > INT64_MAX)
    throw std::overflow_error("shortest distance exceeds int64");
  return static_cast<Weight>(value);
}

struct Piece { Vertices vertices; bool half = false; V center = missing; };
struct Solved { Vertices vertices; Labels values; };
using Cover = std::vector<Piece>;

// The constructor of the recursion: the local split with a peel (Section 5.4 of paper/paper.tex),
// the short local split with the staged fallback, the staged split alone, or
// one of the multilevel splits. The reference entry uses batched restarts.
enum class Constructor { band, adaptive, staged, deep, batch, aligned };

// Radii are fractions of d / radius_divisor.
constexpr std::size_t radius_divisor = 64;

// floor(value * numerator / denominator), exact whenever numerator times
// denominator fits in a word. Both depend only on logarithms of the graph size.
inline std::size_t fraction(std::size_t value, std::size_t numerator, std::size_t denominator) {
  const auto remainder = static_cast<std::uint64_t>(value % denominator);
  return value / denominator * numerator + remainder * numerator / denominator;
}

} // namespace mikan::detail
