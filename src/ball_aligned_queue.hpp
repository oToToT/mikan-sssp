#pragma once

#include <cassert>
#include <cstddef>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

namespace mikan::detail {

// An aligned arrival q from time t has q-t < 4*lowbit(q) whenever
// q > 0. The active word holds exactly the low bits of occupied keys.
// Key zero uses only its list. See Sections 6.3 and 9.5 of the paper.
class BallAlignedQueue {
  using Index = std::size_t;
  static constexpr Index none = std::numeric_limits<Index>::max();
  static Index lowbit(Index q) { return q & (Index{0} - q); }

  struct Record { Index vertex, next; };
  std::vector<Record> records_;
  std::vector<Index> heads_, levels_;
  Index active_ = 0, now_ = 0, advances_ = 0;

public:
  using Entry = std::pair<Index, Index>;

  explicit BallAlignedQueue(Index max_key) {
    if (max_key > (none - 1) / 2)
      throw std::length_error("aligned ball queue exceeds the address space");
    heads_.assign(max_key + 1, none);
    levels_.assign(2 * max_key + 1, 1);
    for (Index w = 4; w < levels_.size(); ++w)
      levels_[w] = 2 * levels_[w / 2];
  }

  // Every increment is at least half the original length. Test this
  // before indexing the table, so even a very long edge is safe.
  Index arrival(Index t, Index w, Index cap) const {
    assert(t <= cap && cap < heads_.size());
    if (w > 2 * (cap - t)) return cap + 1;
    return (t + w) & ~(levels_[w] - 1);
  }

  void push(Entry entry) {
    const auto q = entry.first, a = lowbit(q);
    assert(q >= now_ && q < heads_.size() && (!q || (q - now_) / a < 4));
    records_.push_back({entry.second, heads_[q]});
    heads_[q] = records_.size() - 1;
    active_ |= a;
  }

  bool empty() const { return !active_ && heads_[0] == none; }

  Entry pop() {
    assert(!empty());
    if (heads_[now_] == none) {
      // Every future key is divisible by a. Some key of low bit a
      // is still less than 4a away, so at most four probes suffice.
      const auto a = lowbit(active_);
      now_ &= ~(a - 1);
      do {
        now_ += a;
        ++advances_;
        assert(now_ < heads_.size());
      } while (heads_[now_] == none);
    }
    const auto record = records_[heads_[now_]];
    heads_[now_] = record.next;
    if (record.next == none && now_) {
      // Keys whose low bit is a are odd multiples of a. Of the later
      // ones, only now + 2a can be waiting in the open interval of 4a.
      const auto a = lowbit(now_);
      if (2 * a >= heads_.size() - now_ || heads_[now_ + 2 * a] == none)
        active_ ^= a;
    }
    return {now_, record.vertex};
  }

  void clear() {
    while (!empty()) pop();
    records_.clear();
    now_ = advances_ = 0;
  }

  Index advances() const { return advances_; }
};

} // namespace mikan::detail
