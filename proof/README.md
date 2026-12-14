# Two-grid shortest paths

The [paper](../paper/paper.pdf) describes the proof in Section 9.
Isabelle2026 checks the two-grid solver on signed edge lists, including
a timed Isabelle-LLVM refinement with a reachable negative cycle of
minimum mean when one exists. Its deterministic word-RAM time bound is

$$O\!\left(n + m\,\log^{3/2}n\,\log(nW)/\sqrt{\log\log n}\right).$$

Here $n$ counts vertices, $m$ counts input arcs and $W$ is the maximum of
one and the magnitudes of negative weights. Logarithms are base two and
clamped below by one. The word width also covers the largest positive
weight and the input addresses.

## Public theorems

The [RAM theorem](word_ram/Machine_Run.thy) `word_machine_execution` starts
with $n$, a list of edge triples, the source and arbitrary memory.
It proves a successful run in a single array of words, the decoded
answer, input preservation, the charge bound and the address limit.
The block table and array contents occupy distinct cells even if all
freed space is left unused. With a layout constant $b\ge257$, use the
same sufficient width as for LLVM. The instance for 64-bit inputs is
`input64_machine`. The [compact and rejection bounds](word_ram/Machine_Charges.thy)
apply to the charges of that very run.

For the LLVM statement starting with $n$, the edge list and the source, see
[`witness_execution`](execution/Witness_Run.thy). With sufficient word
width, the LLVM evaluator returns `SUCC r c h`. The final memory $h$
represents the answer in $r$ and preserves the input. The vector $c$
counts instructions actually charged during that run.
[`preserved_run`](array_memory/Array_Memory.thy) cancels the input array’s
reserved credits, so `witness_succeeds` bounds $c$ componentwise by
`witness_credits`. The 1024-bit instance is `input64_execution`.

The following results from [Cycle_Words](cycle_rate/Cycle_Words.thy)
and its dependencies concern the same [edge-list program](cycle_entry/Cycle_Entry.thy).
It takes $n,m,s$ and a represented array of $m$ input triples, preserves
the array and returns a status with the distance and witness arrays.

* `witness_ram_llvm` gives the timed separation-logic triple for
  `wcycle_entry_impl`. The only mathematical hypothesis of
  `witness_ram` is a lower bound on the word length. An out-of-range
  source or endpoint yields an invalid-input status.
* `reachable_cycle_report` shows that a valid input returns a cycle
  exactly when one is reachable and negative. Its array is a
  [simple cycle of original triples](cycle_rows/Cycle_Lift.thy), of
  [minimum mean](cycle_output/Cycle_Mean.thy) among **all** reachable
  nonempty closed walks. Otherwise the array is empty and the
  [distance contract](spec/SSSP_Spec.thy) covers unreachable vertices.
* [`witness_instruction_bound`](cycle_rate/Cycle_Rate.thy) bounds
  the sum of the credits by $2^{95}K$ times
  $1+n+m+\min(m,n^2)\log^{3/2}n\,\log(nW)/\sqrt{\log\log n}$.
  $K$ is the sum of the fixed finite vector `Kcycle_code`. Allocation
  pays per element. Each loop iteration and recursive call pays credit.
* `witness_fits` and `witness_width_log` bound the numerical ranges
  and a cumulative address allowance. On valid inputs with absolute
  weights at most $Y$, $C+9\log_2(n+m+Y+8)$ bits rounded up suffice for
  a fixed layout. Section 9 of the paper accounts for the constant
  factors for moving words, control flow and an explicit stack.
  The instruction set includes multiplication and integer division.

There is also a [sharper bound](active_rate/Active_Rate.thy) for both
programs on valid inputs. Keep the linear term $1+n+m$. In the remaining
term of the bound, replace $\min(m,n^2)$ by $1+m'$ and use only the
compact vertex count $n'$ and compact negative weight bound $W'$.
For detection, and for the witness program on distance answers, the
last factor drops to $\max(1,\log_2(n'W'/g))$. Here $g$ is the
[largest power of two](active_rate/Row_Modulus.thy) up to
$2^{1+\mathrm{bits}(n')}$ dividing every difference of walk weights
from the source to the same compact vertex. The proof includes the
discovery order of DFS and the order in which the program scans rows.

The [array results](public_words/Public_Words.thy) `public_tags` and
`public_distances` give the representation of both outputs. A tag of
0 means invalid input, 1 reports a reachable negative cycle and 3 gives
two arrays of length $n$. A mark is set exactly on reachable vertices.
Only labels at marked vertices are distances.

[Witness_ABI](witness_abi/Witness_ABI.thy) checks the two credit totals
of 275796 and 823294. With a layout allowance of $2^{64}$, the width
formula gives at most 889 bits for unsigned 64-bit counts, endpoints and
source with signed 64-bit weights. The theorem `input64_llvm` instantiates
the triple at 1024 bits for this entire input range. The
[allocation lemmas](witness_abi/Mikan_Alloc_Width.thy) cover a checked
round trip through a 64-bit count. This gives no guarantee that an
allocation fits in physical memory.

For detection alone see [`word_ram_llvm`](public_words/Public_Words.thy)
and [`public_instruction_bound`](public_rate/Public_Rate.thy).
These results use the cost semantics of Isabelle-LLVM with Time. The
constant-factor interpretation of charges, code export, native compilation
and the C++ solver are outside the proof. The top theories use
`Thm_Deps.all_oracles` to reject proofs depending on oracles.

## Build

Run from the repository root with Git and Nix installed. The single-session
replay also needs Python 3.8 or newer.

```sh
proof/setup.sh                     # pinned Isabelle2026, AFP, Graph Library and LLVM with Time
proof/build.sh                     # all proofs in ROOT
proof/build.sh Mikan_Cycle_Rate    # full timed program with witness
proof/build.sh Mikan_Witness_ABI   # concrete 1024-bit instance
proof/build.sh Mikan_Execution     # start with one block of edge triples or an empty heap
proof/build.sh Mikan_Word_RAM      # include the word-addressed implementation and its cost
proof/build.sh Mikan_Public_Words  # full timed program with detection
proof/build.sh Mikan_Grid_Trace    # HOL correctness and recorded charges
proof/build.sh Mikan_Active_Rate   # compact size and maximal residue saving
proof/replay.py                    # fresh check of all project theories
proof/graph_library/build.sh       # both correctness specifications
proof/build.sh Mikan_Batch_Vball   # timed ball search and its dependencies
```

[ROOT](ROOT) lists the sessions. The first build creates reusable heaps
under `tools/home`. The defaults are `MIKAN_ISABELLE_JOBS=2` and
`MIKAN_ISABELLE_THREADS=4`.

[replay.py](replay.py) checks every project theory from source without
reading the incremental project heaps. It keeps the original session
qualifiers and imports, and caches a parent with just the external
libraries. It requires proof checking (`quick_and_dirty` and
`skip_proofs` are both false) and disables editor position reports
with `pide_reports = false`. The default is eight threads. Set
`MIKAN_ISABELLE_THREADS` to change it. The script writes its session
description under `tools/mikan-replay`. A fresh checkout can use either
build command immediately after setup.

As one timing point, on the 10-core Apple M5 with 16 GB, replay of
the 332 project theories at `80244f6edf33` with these options took
539.65 seconds wall time including startup. This used cached external
libraries. Dependency setup, a first build of those libraries and
serialization of incremental project heaps are separate costs.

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
* [`nested_pick_total`](batch/Nested_Block.thy) proves that the block
  search succeeds. [`nested_search_post`](batch/Nested_Decision.thy)
  gives both peel bounds for the same cut.
  [`merge_layers_correct`](band/Band_Execution.thy) covers any number of
  lawful layers. [`nested_bill`](deep/Nested_Accounting.thy) charges the
  three merges on the actual piece lists, with multiplicities.
* [`nested_balance`](batch_grids/Nested_Grid.thy) proves
  $16b\tau^2\le L<64b\tau^2$ for the dyadic depth.
  [`nested_call_price`](batch_grids/Nested_Price.thy) balances the
  local division, the heavy ending and both peels of the wide cuts.
* [`grid_correction_bill`](batch_total/Grid_Correction.thy) bounds one
  correction tree, including [shallow divisions](batch_signed/Small_Grid.thy), discarded attempts and
  merges on the [two grids](batch_grids/Grid_Work.thy).
* [`grid_input_correction_charges`](batch_total/Grid_Input.thy) sums over the
  scales actually visited. In the same file, `grid_log_correction_charges`
  bounds it by $2^{56}m\log^{3/2}n\,\log(nW)/\sqrt{\log\log n}$.
  Empty edge lists incur zero correction charges.
* [`grid_trace_coupled`](grid_trace/Grid_Trace.thy) derives the answers
  and the charged tree from one recursive evaluator. Its
  `traced_correction_bound` keeps repeated requests with multiplicity
  and charges each first small region for its entire subtree.

## From LLVM to one array of words

The [translator](ram_program/Word_Machine.ML) visits the typed definitions
reachable from `wcycle_entry_impl` and builds a second program,
`machine_solver`. It constructs a kernel proof with each definition.
[Machine_Code](ram_program/Machine_Code.thy) states the resulting relation.
The program has two allocation registers and a word-to-word memory.

* [Word_Cells](ram_state/Word_Cells.thy) encodes products and pointers.
  [Word_Store](ram_state/Word_Store.thy) maintains disjoint intervals
  for the live blocks in the proof.
* [Single_Memory](ram_state/Single_Memory.thy) assigns block start $i$
  to address $257i$ and element $i$ to the following 256 cells. It proves
  address injectivity, reads and individual writes, including the
  initialization loop.
* [RAM_Refinement](ram_state/RAM_Refinement.thy) transfers successful
  evaluations through sequencing, recursion, conditionals and loops.
  The target time is the sum of the source vector. The target charges
  [arithmetic](ram_state/RAM_Arithmetic.thy) directly.
  [LLVM_Array_Steps](ram_state/LLVM_Array_Steps.thy) derives the
  effects of array operations on LLVM memory.
  [RAM_Arrays](ram_state/RAM_Arrays.thy) implements them on word addresses.
* [Read_Witness](execution/Read_Witness.thy) recovers the input and
  result from LLVM blocks. [Word_Interface](word_ram/Word_Interface.thy)
  proves the corresponding statements for the RAM, including the empty
  input and the empty witness.

## Word operations and Isabelle-LLVM with Time

[Tick](ram/Tick.thy) counts operations. The [ML audits](ram/Audit.thy)
check selected definitions for uncharged work and array reuse. Timed
refinement theorems state their word-width and workspace hypotheses.

* [Grid widths](batch_gridwords/Separate_Grids_W.thy) and the
  [region test](batch_gridwords/Grid_Gate_W.thy) select the cutoff and
  local and heavy grids. [`wnested_grids_llvm`](batch_gridwords/Nested_Grids_W.thy)
  computes the two wide widths with the same denominator. Given the bit
  table, the setup takes 351 credits and the nested pair takes 180.
  All six configurations fit under the same polynomial width bound.
* The [aligned queue](batch_veb/Aligned_Queue.thy) has timed
  [insert, delete-minimum and drain operations](batch_vball/Aligned_Drain_W.thy).
  [`bsearch.wvsball_llvm` and `aligned_search_total`](batch_vball/Veb_Budget_W.thy)
  give $210\,197(B+1)$ instruction credits for a search with budget $B$,
  including restoring the empty queue.
* [The two-width reader](nested_reader/Nested_Rank_W.thy) uses four monotone
  cursors and $60q + 74G_2 + 71$ copies of `Kcapped` on $q$ records.
  [The prefix proof](nested_reader/Nested_Prefix.thy) handles incomplete
  layers in both directions. [The width bound](nested_reader/Nested_Seed.thy)
  gives $G_2\le 8S$ for surviving seed mass $S$.
  [The timed slice pass](batch_vview/Nested_Live_W.thy) filters once
  and returns the core, pad and both peels, using at most $408P + 36$
  copies of `Kbatch_slice` for a winning end mass $P$.
* [The local trial](batch_vtrial/Local_Cost_W.thy) includes all retries,
  the stop test, the initial budget and the empty trace. The theorem
  `local_grid_ram.wvtrial_llvm` charges $7900B + 7$ copies of `Kvtrial`
  for the sum $B$ of both directions' budgets.
* [The regional trial and transfers](transfer_llvm/Exec_W.thy) include
  `signed_rows.wgs_trial_bound_llvm` and `wmany_llvm`. The former
  restores both scratch arrays. The latter refines the counted
  [distribution over overlapping sublists](merge_ram/Exec_RAM.thy).
  [The merge](merge_llvm/Merge_W.thy) has a timed theorem
  `merge_graph.wmmerge_bound_llvm` for one call, including the bucket
  closure and restoration of the membership array.
* [Reading capped layers](batch_gridreader/Capped_Reader_W.thy),
  [collection](batch_vcollect/Veb_Collection.thy),
  [seeded retries](batch_vdouble/Veb_Recover_W.thy), [record slices](batch_vview/Veb_Slices_W.thy)
  and [heavy cuts](batch_gridheavy/Thin_Records_W.thy) connect searches to divisions.

## Composition

* [The driver](driver/Driver_Rate.thy) includes all attempted divisions.
  [Region_Clock](region_clock/Region_Clock.thy) translates the real-valued
  analysis into integer budgets. [Region_Solver](region_solver/Region_Solver.thy)
  proves `pay_recursion` and `solver_llvm` for the recursive program.
* [A correction](correction_time/Correction_Time.thy) allocates its own
  work arrays. [Scaling](compact_solver/Compact_Solver_W.thy) adds the
  price updates, the final heap pass and rounding. The
  [public solver](public_entry/Public_Entry.thy) includes input validation,
  reachability, compaction, residues and unpacking.
* [Threshold refinement](cycle_threshold/Cycle_Threshold.thy) and its
  [timed loop](cycle_loop/Cycle_Loop_W.thy) find a critical subgraph
  with at most two correction probes per bit. An
  [iterative DFS](cycle_find/Cycle_Find_W.thy) finds a cycle. The
  [output pass](cycle_output/Cycle_Output_W.thy) returns a sized array
  of original arcs.

## Native witness executable

After `proof/build.sh Mikan_Witness_ABI`, run `native/export.sh` and
`native/link_cli.sh`. The [native guide](../native/README.md) describes
the edge-list format, differential tests, and assumptions of the exporter
and C runtime. The native executable is independent of the CMake library.

## Earlier exports

The C++ library and tests use checked-in [baseline exports](generated/).
This build leaves them untouched. For the paper’s earlier solvers and the
sources of these exports, run `proof/setup.sh` and `proof/build.sh` in a
separate checkout of `f269c2e9e990`. Generated LLVM identifiers and function
order can vary.
