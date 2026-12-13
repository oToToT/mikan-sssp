#pragma once

#include <algorithm>
#include <cassert>
#include <cstddef>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

namespace mikan::detail {

// A list per distance and a van Emde Boas set of nonempty list indices.
// Only the minimum is deleted. The tree occupies one fixed array across all
// centers, trials and scales (Section 11.3 of the paper).
class BallVebQueue {
public:
  using Entry = std::pair<std::size_t, std::size_t>;

  explicit BallVebQueue(std::size_t max_key) {
    width_ = 1;
    for (auto x = max_key; x > 1; x >>= 1) ++width_;
    if (width_ >= std::numeric_limits<std::size_t>::digits ||
        (std::size_t{1} << width_) > none / 3)
      throw std::length_error("ball queue exceeds the address space");
    tree_.assign(words(width_), none);
    heads_.assign(max_key + 1, none);
  }

  bool empty() const { return minimum(0, width_) == none; }

  void push(Entry entry) {
    const auto key = entry.first;
    assert(key < heads_.size());
    records_.push_back({entry.second, heads_[key]});
    if (heads_[key] == none) insert(0, width_, key);
    heads_[key] = records_.size() - 1;
  }

  Entry pop() {
    const auto key = minimum(0, width_);
    assert(key != none);
    const auto record = records_[heads_[key]];
    heads_[key] = record.next;
    if (record.next == none) erase_min(0, width_);
    return {key, record.vertex};
  }

  // A stopped trial can leave records in many lists. Visit each occupied
  // index exactly once and retain the allocated record storage.
  void clear() {
    while (!empty()) {
      heads_[minimum(0, width_)] = none;
      erase_min(0, width_);
    }
    records_.clear();
  }

private:
  static constexpr auto none = std::numeric_limits<std::size_t>::max();
  struct Record { std::size_t vertex, next; };
  std::vector<Record> records_;
  std::vector<std::size_t> tree_, heads_;
  unsigned width_;

  static std::size_t words(unsigned w) { return (std::size_t{3} << w) - 4; }

  // At one bit each of the two words holds its index if present, else none.
  // Higher nodes hold the minimum outside the clusters. The summary at
  // root+1 indexes the nonempty clusters in the remaining part of the node.
  std::size_t minimum(std::size_t root, unsigned w) const {
    if (w == 1 && tree_[root] == none) return tree_[root + 1];
    return tree_[root];
  }

  void insert(std::size_t root, unsigned w, std::size_t key) {
    if (w == 1) {
      tree_[root + key] = key;
      return;
    }
    if (tree_[root] == none) {
      tree_[root] = key;
      return;
    }
    if (key < tree_[root]) std::swap(key, tree_[root]);
    const auto low = w / 2, high = w - low;
    const auto i = key >> low;
    const auto child = root + 1 + words(high) + i * words(low);
    const bool fresh = minimum(child, low) == none;
    insert(child, low, key - (i << low));
    if (fresh) insert(root + 1, high, i);
  }

  void erase_min(std::size_t root, unsigned w) {
    if (w == 1) {
      tree_[root + minimum(root, w)] = none;
      return;
    }
    const auto low = w / 2, high = w - low;
    const auto i = minimum(root + 1, high);
    if (i == none) {
      tree_[root] = none;
      return;
    }
    const auto child = root + 1 + words(high) + i * words(low);
    tree_[root] = (i << low) + minimum(child, low);
    erase_min(child, low);
    if (minimum(child, low) == none) erase_min(root + 1, high);
  }
};

} // namespace mikan::detail
