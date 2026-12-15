# Measurements

## Two-grid split

Section 10 of the [paper](../paper/paper.pdf), with the protocol in
its Appendix F, uses the
[raw measurements](results/paper-splits.csv) from commit `2373e3d76339`.
These are medians of five dense solves after a warmup on Apple M5, arm64
macOS, Apple Clang 21. Each input was built once. Each solve began with
a fresh copy of the edge list. The timer includes building the adjacency
index, and excludes checking the result against the LLVM baseline. That
baseline, an earlier verified solver with one merge per split, has since
been replaced: at later commits `mikan::shortest_paths` runs the 256-bit
export of the current proof, and the `verified` column of the harness times
that program.

| Input | Aligned | Exact | Local | LLVM baseline | Aligned with probes |
|---|---:|---:|---:|---:|---:|
| Acyclic | 91.0 | 91.0 | 91.0 | 44.3 | 65.9 |
| Spoked chain | 79.2 | 81.6 | 33.8 | 27.0 | 81.4 |
| Feasible prices | 286.4 | 299.3 | 541.0 | 548.3 | 6.24 |
| Negative cycle | 21.7 | 21.6 | 19.9 | 20.1 | 31.4 |
| Large spoked chain | 1660.7 | 1766.8 | 759.3 | 610.8 | 1801.4 |
| Residues | 5.81 | 5.80 | 5.85 | 29.3 | 1.22 |
| Residues, odd loop | 83.7 | 83.8 | 35.1 | 28.8 | 1.18 |

Times are in milliseconds. The first three columns disable all three
preliminary distance tests to isolate the split in the same C++ solver.
Aligned and exact use two grids. Local and the checked-in LLVM baseline
use one merge per split. The last two columns retain their own early exits.
On these inputs no aligned division was discarded and no wide cut was
made. The largest outer merge took four rounds. The
[test suite](../tests/mikan_test.cpp) uses smaller constants to exercise
branches that these measurements miss.

### The verified library

[library-times.csv](results/library-times.csv) times `mikan::shortest_paths`
with the harness below and `--paper --solvers verified --limit 2`, built at
`c8a9ce6` (512-bit words, no first scan; solver renamed `verified-512`) and
at `1035e5b` (256-bit words with the proved first scan; `verified-256`).
Medians in milliseconds:

| Input | 512 bits, no scan | 256 bits, first scan |
|---|---:|---:|
| Acyclic | 591.0 | 284.8 |
| Spoked chain | 1322.9 | 651.6 |
| Feasible prices | 3448.7 | 4.71 |
| Negative cycle | 9460.8 | 4446.7 |
| Large spoked chain | 35562.9 | 18569.9 |
| Residues | 15.1 | 1.15 |
| Residues, odd loop | 1426.0 | 1.17 |

The first scan answers the feasible prices and both residue inputs; on the
other four it uses its budget of 4m edge examinations and the full search
runs. There the verified library is much slower than the C++ reference. On
the large spoked chain the 256-bit library took 18.6 s, the aligned C++
reference with its preliminary tests (last column of the first table)
1.80 s, and Goldberg–Radzik 3.17 ms, about 10 and 5,900 times less. These
runs were at different commits on the same machine.

### Reproducing the paper tables

Run `python3 paper/measurements.py` to check the two CSV files and print
the tables of the paper from them; the paper build does the same. The
[harness](../tests/benchmark_practical.cpp) also times
four Bellman–Ford variants and optionally the
[SEA 2025 implementation](https://github.com/PaoloLRinaldi/negative_weight_SSSP).
To repeat the full comparison with Clang, check out commit `2373e3d76339`
and use the following commands from the repository root. A separate build keeps the test-only ascent checks
enabled in your usual test tree.

```sh
git submodule update --init proof/third_party/isabelle_llvm_time
git clone https://github.com/PaoloLRinaldi/negative_weight_SSSP tools/sea2025
git -C tools/sea2025 checkout 27baa3002ec275fbda68a26d6c90ac51d2e0aee9
cmake -S . -B build-times -DCMAKE_BUILD_TYPE=Release -DMIKAN_VERIFIED=ON \
    -DCMAKE_CXX_FLAGS=-UMIKAN_TESTING -DMIKAN_CASSIS_DIR="$PWD/tools/sea2025"
cmake --build build-times --target benchmark_practical
build-times/benchmark_practical --paper --limit 2 > build-times/times.csv
python3 paper/measurements.py build-times/times.csv
```

The two-second cutoff applies to the four Bellman–Ford variants. In the
recorded run five warmups timed out. The table generator expects the seven
[inputs](../tests/benchmark_inputs.hpp), all ten solvers and a warmup plus
five trials for every pair that completed its warmup. For a quick check
without the external solver, omit `MIKAN_CASSIS_DIR` and use
`--paper --quick --only spoked` to inspect the CSV directly.

The next three sections describe earlier versions and their own protocols.

## The input-order certificate in the dense entry

The dense entry tries the input edge list in forward, reverse and forward
order when the vertex count is at most the edge count plus one. A pass that
changes no label certifies the distances. Times are median milliseconds per
dense solve at 16,384 vertices, including the passes that fail.

| Graph family | Without certificate | With certificate | Runs certified |
|---|---:|---:|---:|
| Directed grid (held out) | 4.831 | 0.217 | 6/6 |
| Shuffled tree (held out) | 4.808 | 4.757 | 0/6 |
| One negative edge, reverse chain order | 12.367 | 0.156 | 6/6 |
| One negative edge, forward chain order | 11.954 | 0.123 | 6/6 |
| Negative chain, reverse order | 11.538 | 0.238 | 6/6 |
| Same chain, randomly relabeled vertices | 14.907 | 0.243 | 6/6 |
| Bidirectional chain with expensive source edges | 38.522 | 0.113 | 6/6 |
| Negative chain, shuffled input edges | 653.822 | 653.933 | 0/6 |
| Random signed graph, shuffled input edges | 560.288 | 560.308 | 0/6 |

The number of passes was fixed before the two held-out families were
measured. Each of three seeds runs twice per method, in both orders.
[All 108 measurements](results/alternating-probe.csv)

```sh
./tests/reproduce_cpp_integer.sh --probe > alternating-probe.local.csv
```

## Bellman–Ford schedules

Before the certificate existed (revision `13715e4`), the fastest
Bellman–Ford schedule beat the solver on all seven families at 16,384
vertices. This comparison led to the certificate. Times are medians of three
samples, in milliseconds.

| Graph family | Solver | Insertion order | Shuffled | Alternating | Frontier |
|---|---:|---:|---:|---:|---:|
| One negative edge, reverse chain order | 12.575 | 1,032.534 | 538.567 | **0.216** | 3.679 |
| One negative edge, forward chain order | 11.988 | **0.181** | 537.328 | 0.195 | 3.581 |
| Negative chain, reverse order | 12.022 | 1,181.991 | 603.994 | **0.372** | 4.776 |
| Same chain, randomly relabeled vertices | 15.008 | 1,271.364 | 635.591 | **0.390** | 5.059 |
| Bidirectional chain with expensive source edges | 39.268 | 536.369 | 585.890 | **0.154** | 343.726 |
| Same negative chain, shuffled input edges | 669.679 | 642.224 | 625.300 | 1,274.370 | **6.407** |
| Random signed graph, shuffled input edges | 566.273 | 2.677 | 2.844 | 3.128 | **1.316** |

- **Shuffled** permutes the edge list once and reuses it for every pass.
- **Alternating** scans the list forward on odd passes and backward on even
  ones.
- **Frontier** groups edges by tail and revisits only the vertices whose
  labels improved in the previous round.

Each solver gets a fresh copy of the same edge list, and every schedule stops
after `n - 1` rounds. Each family was measured at 512, 2,048, 8,192 and 16,384
vertices. [All 420 measurements](results/bellman-ford-schedules.csv)

```sh
./tests/reproduce_cpp_integer.sh --baselines > bellman-ford-schedules.local.csv
```

## Insertion-order Bellman–Ford

The first comparison, with an earlier version of the solver, at 16,384
vertices. Speedup is the Bellman–Ford time divided by the solver's time.

| Graph family | Edges | Bellman–Ford passes | Bellman–Ford (ms) | Solver (ms) | Speedup |
|---|---:|---:|---:|---:|---:|
| One negative edge, reverse chain order | 65,536 | 16,383 | 1,028.79 | 14.28 | 72.0× |
| One negative edge, forward chain order | 65,536 | 2 | 0.182 | 14.34 | 0.013× |
| Negative chain, reverse order | 65,536 | 16,383 | 1,133.00 | 14.03 | 80.8× |
| Same negative chain, randomly relabeled | 65,536 | 16,383 | 1,185.42 | 17.31 | 68.5× |
| Bidirectional chain with expensive source edges | 49,148 | 16,383 | 574.42 | 39.33 | 14.6× |

On the first four families the solver finishes after its relaxation in
depth-first order, without scaling. The fifth needs scaling and 15 merges.
There Bellman–Ford wins at 512 vertices and loses from 2,048 on:

| Vertices | Edges | Bellman–Ford (ms) | Solver (ms) | Speedup |
|---:|---:|---:|---:|---:|
| 512 | 1,532 | 0.561 | 0.896 | 0.625× |
| 2,048 | 6,140 | 8.94 | 3.96 | 2.25× |
| 8,192 | 24,572 | 144.33 | 18.26 | 7.90× |
| 16,384 | 49,148 | 574.42 | 39.33 | 14.6× |

[All 60 measurements](results/cpp-integer.csv)

```sh
./tests/reproduce_cpp_integer.sh > cpp-integer.local.csv
```

## Component experiments

The target `benchmark_staged_queue` reproduces the ball-search experiment.

```sh
cmake --build build --target benchmark_staged_queue
build/benchmark_staged_queue   # ball search: binary heap against the radix queue
```

Ball search on 65,536 vertices and 393,216 edges, binary heap / radix queue,
in milliseconds: 4.23 / 2.24 for weights below 4, 6.03 / 3.50 below 256 and
6.37 / 4.15 below 32,768. These are the medians of three runs of the program
on an Apple M5 on 16 December 2026, with no build running; each run reports
the median of nine searches.
