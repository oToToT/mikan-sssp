# Two-grid shortest paths

[Theorem 1.1](../paper/paper.pdf#page=2) gives the deterministic word-RAM bound

$$O\!\left(n + m\,\log^{3/2}n\,\log\log n\,\log(nW)\right).$$

Here $n$ counts vertices, $m$ counts input arcs, $-W$ bounds weights from
below and $W\ge 1$. Logarithms in the asymptotic bound are at least one.
[Section 11](../paper/paper.pdf#page=35) gives the implementation argument.
Isabelle checks correctness, the total correction charges and timed
refinements for the operations below. An end-to-end RAM step count and an
end-to-end LLVM instruction bound for this solver remain open.

## Build

Run from the repository root with Git and Nix installed.

```sh
proof/setup.sh                     # pinned Isabelle2026, AFP, Graph Library and LLVM with Time
proof/build.sh                     # all proofs in ROOT
proof/build.sh Mikan_Batch_Total   # just HOL correctness and correction charges
proof/graph_library/build.sh       # both correctness specifications
proof/build.sh Mikan_Batch_Vball   # timed ball search and its dependencies
```

[ROOT](ROOT) lists the sessions. The first build creates reusable heaps
under `tools/home`. The defaults are `MIKAN_ISABELLE_JOBS=2` and
`MIKAN_ISABELLE_THREADS=4`.

## Correctness and charges

* [`grid_public_correct`](batch_signed/Grid_Public.thy) proves that the solver
  returns an answer exactly for valid signed edge lists. The [contract](spec/SSSP_Spec.thy)
  requires a reachable negative cycle or the shortest distances, including
  unreachable vertices. Parallel edges and self-loops are allowed.
* [`grid_public_graph_correct`](graph_library/Grid_Library.thy) checks the same
  answers against the [Isabelle Graph Library](https://github.com/mabdula/Isabelle-Graph-Library).
  [`graph_answer_iff`](graph_library/Library_Agreement.thy) uses the cheapest
  parallel arc for each pair reachable from the source. It compares negative
  cycles and Bellman–Ford labels, and handles isolated sources directly.
  [The Nix package](../flake.nix) hides Isabelle2026's conflicting set-difference
  notation where the library introduces vertex removal.
* [`grid_correction_bill`](batch_total/Grid_Correction.thy) bounds one
  correction tree, including the band fallback, discarded attempts and
  merges on the [two grids](batch_grids/Grid_Work.thy).
* [`grid_input_correction_charges`](batch_total/Grid_Input.thy) sums over the
  scales actually visited. In the same file, `grid_log_correction_charges`
  bounds the sum by $2^{52}m\log^{3/2}n\log\log n\log(nW)$, with each
  base-two logarithm clamped below by one. Empty edge lists incur zero charges.

## Word operations and Isabelle-LLVM with Time

[Tick](ram/Tick.thy) counts operations. The [ML audits](ram/Audit.thy)
check selected definitions for uncharged work and array reuse. Timed
refinement theorems state their word-width and workspace hypotheses.

* [Grid widths](batch_gridwords/Separate_Grids_W.thy) and the
  [region test](batch_gridwords/Grid_Gate_W.thy) select the two grids.
* The [van Emde Boas queue](batch_veb/Veb_Queue.thy) has timed
  [operations](batch_vops/Veb_Operations_W.thy) and [setup](batch_vqsetup/Veb_Setup_W.thy).
  [`bsearch.wvsball_llvm` and `veb_search_total`](batch_vball/Veb_Budget_W.thy)
  give $394\,532\,b(B+1)$ instruction credits for a search with budget $B$,
  including restoring the empty queue.
* [Reading capped layers](batch_gridreader/Capped_Reader_W.thy),
  [local trials](batch_vtrial/Local_Cost_W.thy), [collection](batch_vcollect/Veb_Collection.thy),
  [seeded retries](batch_vdouble/Veb_Recover_W.thy), [record slices](batch_vview/Veb_Slices_W.thy)
  and [heavy cuts](batch_gridheavy/Thin_Records_W.thy) connect searches to divisions.

The C++ library and tests use checked-in [baseline exports](generated/).
This build leaves them untouched. For the paper’s earlier solvers and the
sources of these exports, run `proof/setup.sh` and `proof/build.sh` in a
separate checkout of `f269c2e9e990`. Generated LLVM identifiers and function
order can vary.
