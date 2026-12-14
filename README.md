# Mikan

**Deterministic single-source shortest paths with integer weights that may be negative**

[Paper (PDF)](paper/paper.pdf) · [What is proved](#what-is-proved) · [Isabelle proofs](proof/README.md) · [C++17 quick start](#quick-start) · [LLVM witness executable](native/README.md) · [Measurements](docs/performance.md)

Mikan computes distances from a source in a directed multigraph, marking
unreachable vertices. If a negative cycle is reachable, the algorithm can
return a simple one of minimum mean. Parallel arcs and self-loops are allowed.

## Main result

The deterministic worst-case time on a word RAM is

$$
O\!\left(n + \frac{m\,\log^{3/2}n\,\log(nW)}{\sqrt{\log\log n}}\right).
$$

Here $n$ counts vertices, $m$ counts input edges, and $W$ is the maximum
of one and the magnitudes of the **negative** weights. Logarithms are
base two and clamped below by one. The word size accounts for addresses
and both signs of the input weights.

For $m\ge n\log\log n$ this saves a factor of $\sqrt{\log n\,\log\log n}$
over [Duong's deterministic upper bound](https://arxiv.org/abs/2609.05590).
For $m=\Theta(n)$ the factor is $\sqrt{\log n}\,(\log\log n)^{3/2}$.
These are comparisons of worst-case bounds. The
[measurements](docs/performance.md) show how much the relative times
change with the graph and the preliminary tests.

## How the algorithm saves work

One scaling step recursively prices overlapping pieces and merges the
answers. A wider overlap reduces the number of merge rounds but increases
the work of the recursion. Mikan uses different widths for those jobs.

1. **Separate the skin from the peel.** Recursive calls overlap only on
   the thin *skin* at a cut. A merge on a wider *peel* around the cut
   gives the next merge a larger crossing cost. The algorithm spends
   many rounds on little mass and few rounds on all vertices.
2. **Share the merges.** A division makes several levels of cuts that
   share one chain of merges. Its round bound is independent of the
   number of levels. Both directions of a local search use the same
   remainder. The retained padding pays for exploration beyond a core.
3. **Batch restarts.** A division can get stuck on pieces of small
   diameter. If these pieces own little mass, keep them. Otherwise
   grow balls from entire pieces and cut away more than a quarter of
   the remaining mass, or finish with two heavy searches. Wide cuts
   and heavy endings use a narrower peel inside the outer one.
4. **Round arrivals in the searches.** A cut needs labels that rise by
   at most the edge length and cover at least half the true distance.
   Rounding arrivals down to a multiple of a power of two preserves
   both properties and permits a [constant-time queue](src/ball_aligned_queue.hpp).
   The final shortest distances are exact.

Write $L=\Theta(\log V)$ for compact graph volume $V$ and
$b=\Theta(\log L)$. The search cost per unit of progress at depth
$\tau$ is $O(\tau)$ and the whole-region merge costs $O(L/(b\tau))$.
They balance at $\tau=\Theta(\sqrt{L/b})$. Each unit of mass pays for
$O(L)$ bits of progress per scale. Sections 4–8 of the
[paper](paper/paper.pdf) give the accounting and cycle reconstruction.

## What is proved

[Isabelle-LLVM with Time](proof/README.md) checks the complete aligned
solver from the input edge array to the output arrays. The
[public theorem](proof/cycle_rate/Cycle_Words.thy) includes validity
checks, distances and a reachable negative cycle of minimum mean.
The [instruction bound](proof/cycle_rate/Cycle_Rate.thy) uses the same
growth rate as the paper, with $m$ replaced in the logarithmic term by
$\min(m,n^2)$ and an additional linear scan of the input. The proof
also bounds the word width and cumulative address allowance. The
[execution theorem](proof/execution/Witness_Run.thy) starts with the
edge triples in a concrete LLVM memory and bounds the actual charges of
the successful run.

Isabelle also checks a [translation](proof/ram_program/Machine_Code.thy)
to a program with a single array of machine words. Its
[RAM execution theorem](proof/word_ram/Machine_Run.thy) gives the answer,
preserves the input and bounds the charges and addresses even when the
unused memory starts with arbitrary contents. A
[finer bound on the same run](proof/word_ram/Machine_Charges.thy) uses
only the compact graph in the logarithmic term and accounts for saved
scaling rounds on distance answers.
[Graph Library agreement](proof/graph_library/Grid_Library.thy)
compares the underlying SSSP answers with Bellman–Ford.

Section 9 of the paper accounts for the constant number of elementary
word-RAM operations per charge, including stack management. Code export,
native compilation and the handwritten C++ library are outside the
checked proof.

Run `proof/setup.sh` once, then `proof/build.sh` for incremental builds
or `proof/replay.py` to check every project theory from source with
cached external libraries. See the [proof guide](proof/README.md#build).

To run the aligned solver with a minimum-mean cycle witness after the
proof build, use the [optional native driver](native/README.md).

```sh
native/export.sh
native/link_cli.sh
printf '3 3 0\n0 1 6\n1 2 -3\n2 1 1\n' | tools/mikan-llvm/mikan_witness
```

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
  `SsspStatus::reachable_negative_cycle` with no labels. The witness
  depends on the entry point.

| Entry point | Search | Negative result |
|---|---|---|
| [Formal program](proof/cycle_entry/Cycle_Entry.thy) `wcycle_entry_impl` | Aligned | Minimum-mean simple cycle of original triples |
| `mikan::reference::aligned_shortest_paths` | Aligned | Simple path and simple negative cycle of original edge IDs |
| `mikan::reference::shortest_paths` | Exact | Same witness contract as the aligned reference |
| `mikan::shortest_paths` with `MIKAN_VERIFIED=ON` | Earlier LLVM baseline | Detection only |

For either C++ reference entry, the source path in `result.witness.path`
ends at the start of `result.witness.cycle`. The two lists may meet only
there. On success both lists are empty. The sparse variants have the
same guarantees. The exact search variant incurs an additional
$\sqrt{\log\log n}$ factor in the paper's logarithmic term.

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
calls are split by a division of depth one. The [tests](tests/mikan_test.cpp) exercise both ways
a batch can end and check the resulting distances and cycle decisions
against Bellman–Ford. Coarser grids exercise positive peel widths.

The [paper measurements](docs/performance.md#two-grid-split) compare
three splits with the preliminary distance tests disabled. For example,
the aligned split took 286 ms on the graph with feasible prices and
the older local split took 541 ms. On the large spoked chain the
respective times were 1661 ms and 759 ms. None of the measured inputs
triggered a wide cut.
