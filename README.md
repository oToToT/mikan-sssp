# Mikan

**Deterministic single-source shortest paths with integer weights that may be negative**

[Paper (PDF)](paper/paper.pdf) · [What is proved](#what-is-proved) · [Isabelle proofs](proof/README.md) · [C++17 quick start](#quick-start) · [Measurements](docs/performance.md)

Mikan computes the distance from a source to every vertex of a directed
graph, marking unreachable vertices. If the source can reach a negative
cycle, Mikan reports its existence without returning a cycle witness.
Parallel edges and self-loops are allowed.

## Main result

**Theorem 1.1** of the [paper](paper/paper.pdf#page=4) gives the following
deterministic worst-case running time on a word RAM.

$$
O\!\left(n + m\,\log^{3/2} n\,\log(nW)\right).
$$

Here $n$ is the number of vertices, $m$ is the number of edges, and every
edge weight is at least $-W$, with $W \ge 1$. Only negative weights enter
$W$. We take logarithms to be at least one. The word size also accounts
for the largest absolute input weight.

This saves a factor of $\sqrt{\log n}$ over
[Duong's bound](https://arxiv.org/abs/2609.05590v2) when $m \ge n\log\log n$.
For $m = \Theta(n)$ the factor is $\sqrt{\log n}\,\log\log n$. These
comparisons concern worst-case upper bounds. Duong's algorithm also returns
a negative cycle as a witness.

[Section 8](paper/paper.pdf#page=50) proves the bound (Theorem 8.6). Its
last step, [aligned labels](paper/paper.pdf#page=40) in every search
(Section 6.3), is available as
`reference::aligned_shortest_paths`. With exact distances in every search
the bound has one more factor of $\sqrt{\log\log n}$. That
algorithm is `reference::shortest_paths` in the [C++ reference](src/mikan.cpp).
Isabelle checks correctness and charges of Mikan, with the residue test
added; [Section 9](paper/paper.pdf#page=54) of the paper states exactly
what is checked.
[The proof guide](proof/README.md) maps the arguments to the checked
theorems.

## How the algorithm saves work

The algorithm splits a graph into overlapping pieces, solves each piece
recursively, then merges the answers. Overlap costs work because the same
vertex can occur in several recursive calls. It also helps the merge
because a path can travel farther before it must switch pieces.

1. **Use two widths.** The *band split* duplicates only a thin layer,
   the **skin**, across a cut in the recursion. A separate merge solves
   a wider **peel** around the cut using the answers already computed.
   This lets the algorithm spend many rounds on a small set of vertices
   and few rounds on the whole graph. This alone gives the intermediate
   bound $O(n + (m+1)\log^2 n\log(nW)/\log\log n)$.
2. **Share merges across levels.** The *deep split* makes several levels
   of cuts with a common peel width. It can then merge directly from the
   leaves. The round bound depends on the width and is independent of
   the depth of the cut tree. Sharing a pair of merges across levels
   saves the second factor of $\log\log n$, even after accounting for
   the work of restarted divisions.
3. **Batch the restarts.** Keep large middle pieces as leaves and finish
   the division. Count each vertex only in the leaf that owns it. If
   the large leaves own little mass, the other leaves can pay for the
   merge. Otherwise, grow balls from sets of vertices in the current
   remainder. Each completed batch removes more than a quarter of its
   mass. The total mass divided in one call is at most four times the
   starting mass.
4. **Limit search growth and separate the grids.** Reject a block if
   its ball more than doubles in mass. The removed core now pays for both
   directions of a search. Inside a division the algorithm can afford a
   longer grid because the leaves earn many credits. Between divisions,
   wider peels allow a shorter grid. Together with a reusable
   [van Emde Boas queue](src/ball_veb_queue.hpp), this lets a division
   aim for $\sqrt L/4$ bits of progress at once, with $L$ of order
   $\log V$ for compact graph volume $V$.
5. **Give a cut between divisions two peels.** A wider peel shortens the
   grid between divisions, but the merge that prices a peel needs one
   round per shell. A narrow peel inside the wide one takes that merge.
   A second merge prices the wide peels from the narrow ones, and a third
   runs on all vertices. A slightly shallower division then balances
   the costs at $\sqrt{L\log L}$ per unit of credit.
6. **Let long edges arrive at round times.** A search needs labels
   that rise along an edge by at most its length and stay within a
   factor two of the distance. Rounding the arrival over an edge
   of length $w$ down to a multiple of a power of two near $w/2$ keeps
   both properties. Every waiting key is then less than four times its
   lowest set bit ahead of the current one, and a
   [queue with one word of low bits](src/ball_aligned_queue.hpp)
   costs constant time per edge. The division returns to depth
   $\sqrt L/4$ and every cost is $O(\sqrt L)$ per unit of credit.

[Section 2 of the paper](paper/paper.pdf#page=7) starts with a four-vertex
example and illustrates the merges. [Section 3](paper/paper.pdf#page=11)
gives an illustrated overview of the new ideas. [Appendix A](paper/paper.pdf#page=71)
traces how the algorithm developed, including why we doubled the original merge
limit when proving correctness.

## What is proved

The formal results cover Mikan, including both peels of a wide cut, the
balanced depth and the third merge. [Section 9](paper/paper.pdf#page=54) of
the paper states what is checked and what remains.

[`grid_public_correct`](proof/batch_signed/Grid_Public.thy) proves correctness
for signed edge lists with unbounded integer weights.
[`grid_public_graph_correct`](proof/graph_library/Grid_Library.thy) checks the
answers against the Isabelle Graph Library's negative cycles and Bellman–Ford
distances. Isabelle/HOL also
[bounds the total correction charges](proof/batch_total/Grid_Input.thy)
by $O(m\log^{3/2}n\log(nW))$, including failed attempts,
fallback calls and merges. [Section 8](paper/paper.pdf#page=52) of the paper
accounts for implementing these charges on a word RAM.

Isabelle-LLVM with Time covers [individual operations](proof/README.md#word-operations-and-isabelle-llvm-with-time),
including grid selection and budgeted search with an integer queue.
An end-to-end timed refinement of the two-grid solver remains open.
The handwritten C++ implementation is tested separately.

Run `proof/setup.sh` once, then `proof/build.sh` to check all the proofs.
See the [build instructions](proof/README.md#build) for individual sessions.

## Quick start

The C++17 library uses signed 64-bit edge weights and distances. With Clang on
a 64-bit host, CMake enables `MIKAN_VERIFIED` by default. This links the
**baseline LLVM solver**. Its generated code is in the repository, so
building the library does not require Isabelle. Initialize the runtime
submodule before building.

```sh
git submodule update --init proof/third_party/isabelle_llvm_time
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build
(cd build && ctest --output-on-failure)
```

Link your CMake target to `mikan`. This is the graph from Section 2.
The cheapest path to vertex 3 goes through vertices 2 and 1 and costs
$5 - 4 + 1 = 2$.

```cpp
#include <mikan/mikan.hpp>
#include <iostream>

int main() {
    mikan::DirectedGraph graph(4);
    graph.add_edge(0, 1, 2);
    graph.add_edge(0, 2, 5);
    graph.add_edge(2, 1, -4);
    graph.add_edge(1, 3, 1);

    const auto result = mikan::shortest_paths(graph, 0);
    if (result.sssp.status == mikan::SsspStatus::reachable_negative_cycle) {
        std::cout << "reachable negative cycle\n";
        return 0;
    }
    const auto& label = result.sssp.distance.at(3);
    if (label.kind == mikan::DistanceKind::finite) {
        std::cout << label.value << '\n';  // 2
    }
}
```

- [`shortest_paths`](include/mikan/mikan.hpp) returns one label per vertex.
- `shortest_paths_sparse` returns only reachable vertices, sorted by ID.
  Its storage is independent of the declared vertex count.
- On a reachable negative cycle, both return
  `SsspStatus::reachable_negative_cycle` with no labels.

| Condition | Exception |
|---|---|
| Invalid source in a solver call or invalid endpoint in `add_edge` | `std::out_of_range` |
| A finite shortest distance falls outside the signed 64-bit range | `std::overflow_error` |
| An intermediate value in the C++ reference solver falls outside the signed 128-bit range | `std::range_error` |
| Verified build with at least $2^{50}$ edges, or a dense result requiring at least $2^{63}$ labels | `std::length_error` |

### Other build options

- **C++ reference solver.** Configure with `-DMIKAN_VERIFIED=OFF` to use
  the handwritten solver through the same API. This is the default with
  compilers other than Clang. The reference solver requires signed 128-bit
  integer support. In a verified build, link `mikan_reference` to call
  `mikan::reference::shortest_paths` or its sparse variant directly.
- **Checked edge order.** In a verified build, link `mikan_checked` and
  include [`mikan/checked.hpp`](include/mikan/checked.hpp) for
  `checked_adaptive_sssp` and `checked_adaptive_sssp_sparse`. C++ can
  propose an order in which to scan the edges. The [baseline LLVM code](proof/generated/mikan_entry.ll)
  computes the answer, falling back to the full solver if the scans are
  inconclusive.

## What runs at practical sizes

The C++ reference uses the separate grids at mass 256 and above, with
$\tau=4$ for every graph that fits in the current implementation. Smaller
calls are split by a division of depth one. The [tests](src/mikan.cpp) exercise both ways
a batch can end and check the resulting distances and cycle decisions
against Bellman–Ford. Coarser grids exercise positive peel widths.

The following measurements predate the switch to batched restarts.
They give median times for one sparse call on arm64
macOS with Apple Clang 21. The first two rows use the same graph. Its
edge order determines whether the initial scans can certify all distances.

| Graph | Vertices | Edges | Library LLVM baseline | Earlier C++ reference |
|---|---:|---:|---:|---:|
| DAG, edges grouped by tail in topological order | 50,000 | 200,000 | 0.544 ms | 1.262 ms |
| Same DAG, original edge order | 50,000 | 200,000 | 43.126 ms | 64.199 ms |
| Random graph with feasible prices | 20,000 | 100,000 | 542.627 ms | 5.627 ms |
| Chain with expensive edges from the source | 262,144 | 786,429 | 604.837 ms | 855.567 ms |

The measured C++ reference included a bounded FIFO scan. The
[full comparison](docs/performance.md#band-constructor) also isolates the
choice of split. On the four inputs that reached scaling, the band split
took 6–40% longer than the baseline in C++. None of the timed runs used
the deep split.
