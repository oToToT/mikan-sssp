#pragma once

// The shared core of the reference solver: bit scaling and the recursive
// correction of a price, with ball searches, the ordered merge and the
// negative-cycle witness. One subclass per split builds the correction of a
// large piece (correct). Members are protected for the splits and the tests.

#include "ball_aligned_queue.hpp"
#include "ball_radix_queue.hpp"
#include "ball_veb_queue.hpp"
#include "reference/graph.hpp"

#include <array>
#include <optional>

namespace mikan::detail {

// The records of a ball search, (distance, vertex) in the order settled, and
// the distance of the first layer that the budget left unfinished.
struct Ball {
  std::vector<HeapEntry> points;
  Weight incomplete_at = INT64_MAX;
};

// The outcome of a search for a cut around one center.
enum class Search { light, heavy, unfinished };

// A center whose ball is kept between attempts, on one side.
struct CenterBall { int side; Ball records; };

class Scaling {
public:
  // Expensive checks of invariants, off by default. The tests turn them on.
  static inline bool self_checks = false;

  Scaling(const Graph &graph, SolverStats &statistics);
  virtual ~Scaling() = default;

  // Exact distances from the source on the compact graph.
  std::vector<Wide> solve();

protected:
  // A price on the piece vs with diameter bound d whose costs are at
  // least -2: the split of the subclass and its merges.
  virtual Labels correct(const Vertices &vs, std::size_t d, unsigned depth) = 0;

  const Graph &g;
  SolverStats &stats;
  Vertices mass, member, index, seen;
  std::array<Vertices, 2> banned;
  Labels cost, distance;
  std::optional<BallRadixQueue> outer_queue;
  std::optional<BallVebQueue> batch_queue;
  std::optional<BallAlignedQueue> aligned_queue;
  std::vector<unsigned> bit_lengths;
  BallRadixQueue ball_queue;
  std::size_t region_epoch = 0, ball_epoch = 0, ban_epoch = 0, log_mass;
  std::size_t merge_rounds = 0;

  static std::size_t renew(Vertices &marks, std::size_t &epoch);
  std::size_t region(const Vertices &vertices);
  std::size_t volume(const Vertices &vs) const;
  void reserve_ban_marks();
  void prepare_deficits();
  [[noreturn]] void failed(const Vertices &vs, const Labels &labels, V v);

  Ball ball(V center, int side, std::size_t region_id, std::size_t excluded,
            Weight cap, std::size_t budget);
  Ball ball_from(const V *seeds, std::size_t count, int side, std::size_t region_id,
                 std::size_t excluded, Weight cap, std::size_t budget);
  template<class Queue>
  Ball ball_from(Queue &queue, const V *seeds, std::size_t count, int side,
                 std::size_t region_id, std::size_t excluded, Weight cap, std::size_t budget);

  Labels merge(const Vertices &vs, const std::vector<Solved> &children, std::size_t bound,
               Weight ascent = 0);
  void check_ascents(const Vertices &vs, std::size_t region_id,
                     const std::vector<std::vector<std::pair<V, V>>> &copies,
                     std::size_t count, Weight ascent);
  Labels potential(const Vertices &vs, std::size_t d, unsigned depth);
  unsigned residue_bits(unsigned cap, std::vector<std::uint64_t> &sums) const;
};

} // namespace mikan::detail
