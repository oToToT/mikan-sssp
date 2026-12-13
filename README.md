# Mikan

**Deterministic single-source shortest paths with integer weights that may be negative**

[Paper (PDF)](paper/paper.pdf) · [What is proved](#what-is-proved) · [Isabelle proofs](proof/README.md) · [C++17 quick start](#quick-start) · [Measurements](docs/performance.md)

Mikan computes the distance from a source to every vertex of a directed
graph, marking unreachable vertices. If the source can reach a negative
cycle, Mikan reports its existence without returning a cycle witness.
Parallel edges and self-loops are allowed.

## Main result

**Theorem 1.1** of the [paper](paper/paper.pdf#page=2) gives the following
deterministic worst-case running time on a word RAM.

$$
O\!\left(n + m\,\log^{3/2} n\,\log\log n\,\log(nW)\right).
$$

Here $n$ is the number of vertices, $m$ is the number of edges, and every
edge weight is at least $-W$, with $W \ge 1$. Only negative weights enter
$W$. We take logarithms to be at least one. The word size also accounts
for the largest absolute input weight.

The **batched split with separate widths** saves a factor of $\sqrt{\log n}/\log\log n$ over
[Duong's bound](https://arxiv.org/abs/2609.05590v2) when $m \ge n\log\log n$.
For $m = \Theta(n)$ the factor is $\sqrt{\log n}$. These
comparisons concern worst-case upper bounds. Duong's algorithm also returns
a negative cycle as a witness.

[Section 11](paper/paper.pdf#page=35) proves the bound and describes the
two grids and the integer queue used by the [C++ reference](src/mikan.cpp).
[Isabelle/HOL](proof/README.md#batched-split-with-separate-widths) proves
correctness on the original edge list and bounds the total correction
charges by $O((m+1)\log^{3/2}n\log\log n\log(nW))$. The proof of
the word-RAM cost of implementing those charges is in the paper.
Isabelle-LLVM with Time now covers the [grid computations](proof/batch_gridwords/Separate_Grids_W.thy)
and a [budgeted ball search](proof/batch_vball/Veb_Budget_W.thy) using
the integer queue. The end-to-end LLVM instruction bound for this solver
remains open.

For the **common-width** version in [Section 10](paper/paper.pdf#page=31),
[Isabelle](proof/README.md#batched-split) proves correctness from the original
edge list and bounds the total work charged to all scaling rounds. In Isabelle-LLVM with Time,
[`make_pair_llvm`](proof/batch_pair/Make_Pair_W.thy) bounds the cost of
building both merge nodes from the sorted domain, graph and grid data,
and initialized workspaces. It covers all divisions and retries.
[`execute_pair_llvm`](proof/batch_join/Join_Run_W.thy) proves that the
two nodes merge the child solutions correctly, given a timed solver
for the recursive calls. It reuses the inner answer once in the wide
merge. [Section 12](paper/paper.pdf#page=46) explains how the proof
accounts for that slot and for early failure. The end-to-end LLVM
bound for the batched solver remains open. The band solver has an
end-to-end LLVM instruction bound.

## How the algorithm saves work

The algorithm splits a graph into overlapping pieces, solves each piece
recursively, then merges the answers. Overlap costs work because the same
vertex can occur in several recursive calls. It also helps the merge
because a path can travel farther before it must switch pieces.

1. **Use two widths.** The *band split* duplicates only a thin layer,
   the **skin**, across a cut in the recursion. A separate merge solves
   a wider **peel** around the cut using the answers already computed.
   This lets the algorithm spend many rounds on a small set of vertices
   and few rounds on the whole graph. Theorem 1.2 gives the intermediate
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

[Section 2 of the paper](paper/paper.pdf#page=4) starts with a four-vertex
example and illustrates the merges. [Appendix A](paper/paper.pdf#page=55)
traces how the algorithm developed, including why we doubled the original merge
limit when proving correctness.

## What is proved

Isabelle2026 checks five solvers against one contract. They differ in how
far the proof follows the code.

| Solver | Object of the theorem | Proved |
|---|---|---|
| **Separate widths** · Theorem 1.1 | The HOL function [`grid_public`](proof/batch_signed/Grid_Public.thy), on unbounded integers | Correctness on every input and a [bound on the correction charges](proof/batch_total/Grid_Input.thy) of $O((m+1)\log^{3/2} n\log\log n\log(nW))$. |
| **Common-width batch** · Theorem 1.4 | The HOL function [`batch_public`](proof/batch/Batch_Public.thy), on unbounded integers | Correctness on every input and a [bound on the correction charges](proof/batch_ram/Batch_Input_Bill.thy) of $O((m+1)\log^{15/8} n\log(nW)/\sqrt{\log\log n})$. |
| **Deep split** · Theorem 1.3 | The HOL function `deep_public`, on unbounded integers | Correctness on every input. A bound of $O((m+1)(\log n/\log\log n)^2\log(nW))$ on the work charged to its scaling rounds. |
| **Band split** · Theorem 1.2 | The step-counted program `rpublic` and the generated LLVM function `mikan_verified`, on unbounded integers | Correctness on every input, the number of unit-cost RAM steps, the size of every stored number, and the LLVM instructions executed. |
| **Baseline** · one merge per split | The generated LLVM functions `mikan_sparse` and `mikan_dense`, which the C++ library runs | Correctness on every 64-bit input, and the LLVM instructions executed. |

The proofs contain no `sorry` and no `quick_and_dirty`. The batched, deep and band
theories also check that their theorems below depend on no oracle, and the
library export checks its code equations in the same way.

### The contract

[`SSSP_Spec.thy`](proof/spec/SSSP_Spec.thy) imports only `Main`. An arc is a
triple (tail, head, weight), a walk is a list of arcs, and its weight is the
sum of their weights (abridged):

```isabelle
datatype shortest_path_result = Negative_Cycle | Overflow | Distances "int option list"

definition "reachable_negative_cycle arcs source ⟷
  (∃vertex cycle. reachable arcs source vertex ∧
     is_arc_walk arcs vertex cycle vertex ∧ walk_weight cycle < 0)"

definition "is_shortest_distance arcs source vertex distance ⟷
  (∃walk. is_arc_walk arcs source walk vertex ∧ walk_weight walk = distance) ∧
  (∀walk. is_arc_walk arcs source walk vertex ⟶ distance ≤ walk_weight walk)"

definition "correct_shortest_paths distance_fits vertex_count arcs source answer ⟷
  (case answer of
     Negative_Cycle ⇒ reachable_negative_cycle arcs source
   | Overflow ⇒ ¬ reachable_negative_cycle arcs source ∧
       (∃vertex distance. is_shortest_distance arcs source vertex distance ∧ ¬ distance_fits distance)
   | Distances labels ⇒ ¬ reachable_negative_cycle arcs source ∧ length labels = vertex_count ∧
       (∀vertex < vertex_count. case labels ! vertex of
          None ⇒ ¬ reachable arcs source vertex
        | Some distance ⇒ is_shortest_distance arcs source vertex distance ∧ distance_fits distance))"
```

The unbounded solvers use `correct_unbounded_shortest_paths`, in which every
distance fits and `Overflow` never applies. The 64-bit entries use
`fits_signed_64_bits`. On a valid graph at most one answer satisfies the
contract (`correct_shortest_paths_unique`).

### Batched split with separate widths

[Theorem 12.1](paper/paper.pdf#page=39) describes the formal result for
the fastest algorithm. [`grid_public_correct`](proof/batch_signed/Grid_Public.thy)
checks the distance and negative-cycle contract above.
[`grid_input_correction_charges`](proof/batch_total/Grid_Input.thy) bounds
the work charged to the scaling rounds actually visited, including a
possible failing round.

Let $V$ be the mass after compaction, $x=2^b$ and $L=x^8$. The
[charge per scale](proof/batch_total/Grid_Scales.thy) is at most
$3(25\,283\,682b+7\cdot2^{25})Vx^{12}$. Here $x^{12}=L\sqrt L$.
The charge includes discarded divisions, all four merges and the band
fallback on small calls. The search term assigns $O(b)$ per unit of
explored mass. For a ball search with budget $B$, the
[LLVM proof](proof/batch_vball/Veb_Budget_W.thy) gives a bound of
$394\,532\,b(B+1)$ instruction credits. It includes draining a stopped
search and covers every order of equal-distance vertices. The caller
supplies the graph, mask and initialized workspace.
[Queue setup](proof/batch_vqsetup/Veb_Setup_W.thy) is linear in the
compact input size. [Section 12](paper/paper.pdf#page=39) explains how
the queue and search proofs fit together.

### Batched split with a common width

[Batch_Public](proof/batch/Batch_Public.thy) proves that `batch_public`
returns an answer exactly on valid inputs and that every answer satisfies
the contract above. [Batch_Scales](proof/batch/Batch_Scales.thy) bounds
the sum of correction charges over the scaling rounds actually visited,
including a possible last round that detects a negative cycle.

For a compact graph of volume $V$, take $b$ as in Section 6 of the
paper and $x=2^b$. The charge per scale is at most
$6(5\,441\,680+16\cdot2^{25})Vx^{15}/\sqrt b$. This includes discarded
divisions and the band solver on small calls. The input-size bound
uses $x^{30}/b=x^{22}(L/b)$, with $L=x^8$. Both factors on the right
are nondecreasing in $V$. This matters when most vertices are unreachable.

[Section 12](paper/paper.pdf#page=39) explains how the charge is defined.
The [proof guide](proof/README.md#batched-split) tracks which operations
have been refined to machine words.

### Deep split

The theorems are in [`Deep_Scale_Bill.thy`](proof/deep/Deep_Scale_Bill.thy)
and [`Deep_Input_Bill.thy`](proof/deep_ram/Deep_Input_Bill.thy) (abridged):

```isabelle
theorem deep_public_correct:
  "(∃r. deep_public n A s = Some r) ⟷ valid_unbounded_input n A s"
  "deep_public n A s = Some r ⟹ correct_unbounded_shortest_paths n A s r"

theorem deep_input_correction_charges:    (* for valid_unbounded_input n A s *)
  "sum_list (map deep_scale_charge deep_scales) ≤ deep_input_bill n (length A) (weight_bound A)"

definition "deep_input_bill n m W = (log 2 (n * W) + 3) *
  (9 * (25317896 + 7 * 2^25) * (3 * min m (n * n) + 1) * (input_ratio n)^2)"
definition "input_ratio n = 2048 * (2 * bits n + 4) / max 1 (bits (bits n - 1))"
```

| | |
|---|---|
| **Input** | A vertex count `n`, a list `A` of arcs with integer weights of any size, and a source `s`. Parallel arcs and self-loops are allowed. The input is valid when `s < n` and every endpoint is below `n`. |
| **Output** | `None` exactly on invalid input. Otherwise `Negative_Cycle` if the source reaches one, else one exact distance per vertex, with `None` for an unreachable vertex. |
| **Cost** | `deep_scales` lists the scaling rounds that the run visits. `deep_scale_charge` is the work charged to one round for its searches, trial passes and merges, including restarted divisions and the band fallback. With `bits n` $=\lfloor\log_2 n\rfloor+1$ and `W = weight_bound A`, the largest magnitude of a negative weight and at least 1, the total is $O((m+1)(\log n/\log\log n)^2\log(nW))$. |
| **Machine cost** | [Section 9](paper/paper.pdf#page=29) turns the charges into word-RAM time. Isabelle proves an [LLVM instruction bound for all attempts and the sorted wide lists](proof/deep_llvm/Deep_Prepare_W.thy). Assembly of the merge nodes and the full recursive LLVM bound remain open. |

### Band split

[`Public_Mag.thy`](proof/ram/Public_Mag.thy) states the result for `rpublic`,
a program on a unit-cost RAM that starts from the raw arc list. `tval` is its
value, `ttime` its number of steps and `tmag` the largest number that any
step writes:

```isabelle
corollary rpublic_word_ram:
  "(∃r. tval (rpublic n A s) = Some r) ⟷ valid_unbounded_input n A s"
  "tval (rpublic n A s) = Some r ⟹ correct_unbounded_shortest_paths n A s r"
  "valid_unbounded_input n A s ⟹ ttime (rpublic n A s) ≤ public_bound n (length A) (weight_bound A)"
  "tmag (rpublic n A s) ≤ 2 ^ 62 * (n + length A + mag A + 2) ^ 4"
```

| | |
|---|---|
| **Input and output** | As for the deep split. |
| **Time** | `public_bound n m W` is $O(n+m+(\min(m,n^2)+1)\log^2 n\,\log(nW)/\log\log n)$ steps, with explicit constants (`public_bound_explicit`). An array access, an arithmetic operation or a comparison is one step. |
| **Word size** | `mag A` is the largest endpoint or absolute weight in the input. Every stored number has $O(\log(n+m+\mathtt{mag}\,A))$ bits. |
| **Against Duong** | For $n\ge16$, `public_bound` times $\log_2\log_2 n$ is at most $2^{66}$ times $(m+n\log\log n)\log^2 n\log(nW)$ (`public_below_duong`). |

[`Mikan_W.thy`](proof/mikan_llvm/Mikan_W.thy) refines `rpublic` to LLVM code.
`mikan_export_llvm` is the Hoare triple of the [exported
function](proof/README.md#export-and-run-the-public-band-solver), which
computes on 1024-bit words (abridged):

```isabelle
lemma mikan_export_llvm:
  assumes "n ≤ 2^64" "m = length A" "m ≤ 2^64"
    "⋀u v w. (u,v,w) ∈ set A ⟹ u ≤ 2^64 ∧ v ≤ 2^64 ∧ fits_signed_64_bits w"
  shows "llvm_htriple ($lift_acost (ttime (rpublic n A s) *m Kmikan) ** ‹inputs›)
           (mikan_word_abi (ni, mi, si, Ai))
           (λr. (EXS x. ↑(wpub_entry_rel n x (tval (rpublic n A s))) ** wpub_result_assn x r) ** ‹inputs›)"
```

`Kmikan` is a fixed vector of LLVM instruction credits, so the run spends at
most `ttime` copies of it. On valid input that is at most `public_bound`
copies (`mikan_public_credit_bound`). `wpub_entry_rel` says that the returned
tag and arrays encode the value of `rpublic` (`mikan_public_observe`). The
premises hold for all 64-bit inputs, including those that the solver rejects.

### Baseline, in the C++ library

```c
void mikan_sparse(const Edge *edges, int64_t m, uint64_t n, uint64_t source, mikan_sparse_result *out);
void mikan_dense (const Edge *edges, int64_t m, uint64_t n, uint64_t source, mikan_dense_result  *out);
```

| | |
|---|---|
| **Input** | An array of `m` edges, each two 64-bit endpoints and a signed 64-bit weight, the vertex count `n` and the source. The theorems have no other premise. |
| **Rejected** | Status 3: the source is not a vertex. Status 4: an endpoint is not a vertex. Status 5: $m\ge2^{50}$. |
| **Output** | Status 0: the distances. `mikan_sparse` returns the reachable vertices in increasing order, each with its distance. `mikan_dense` returns one label per vertex. Status 1: the source reaches a negative cycle. Status 2: some shortest distance does not fit in a signed 64-bit integer. Status 6, `mikan_dense` only: $n\ge2^{63}$. |
| **Time** | `mikan_sparse` executes at most `solve_total m + 180m + 200` of *each* of the 37 kinds of LLVM instruction, and `mikan_dense` at most `solve_total m + 119m + 24n + 100`. `solve_total m` is $O(m\log^2 m)$ with explicit constants. It contains a factor 127, the most scaling rounds that 64-bit inputs allow. |
| **Memory safety** | The edge array is left unchanged. The result arrays are freshly allocated. |

The theorem for `mikan_sparse`, from [`Entry.thy`](proof/entry/Entry.thy)
(abridged; `mikan_dense_correct` has the same form):

```isabelle
theorem mikan_sparse_correct:
  "llvm_htriple
     ($ecredits (sparse_bound (length es)) ** $$ ''store'' 1 ** ↿ll_pto old out ** ‹inputs›)
     (mikan_sparse_into ep mi ni si out)
     (λ_. EXS r. (EXS x. ↑(sparse_entry_post n es src x) ** public_result_assn x r)
            ** ↿ll_pto r out ** ‹inputs›)"

definition "sparse_entry_post n es src x ⟷ (if input_ok n es src
   then fst x ≤ 2 ∧ correct_sparse_encoding n es src (public_answer x) ∧ public_ok x
   else x = (check_status n es src, 0, [], []))"
```

`correct_sparse_encoding` requires sorted, distinct vertex IDs below `n` and
applies `correct_shortest_paths fits_signed_64_bits` to the labels they encode.

### All the theorems

| Theorem | Level | Says |
|---|---|---|
| `correct_shortest_paths_unique` | contract | On a valid graph, at most one answer satisfies the contract. |
| [`contract_matches_library`](proof/graph_library/Library_Agreement.thy) | contract | For a source with an outgoing arc, the contract's negative cycles, reachable vertices and distances are those of the [Isabelle Graph Library](https://github.com/mabdula/Isabelle-Graph-Library)'s Bellman–Ford. |
| [`batch_public_correct`](proof/batch/Batch_Public.thy) | algorithm | The batched solver satisfies the public contract. |
| [`batch_all_scale_bills`](proof/batch/Batch_Scales.thy), [`batch_input_correction_charges`](proof/batch_ram/Batch_Input_Bill.thy) | algorithm | The total batched charge in terms of the compact graph and the original input. |
| [`seed_pair.paired_charge`](proof/batch_ram/Batch_Doubling.thy) | search budgets | Both directions and all retries cost at most 16 times the removed mass in budget units on a light cut. |
| [`batch_probe.wprobe_llvm`](proof/batch_llvm/Batch_Probe_W.thy) | timed LLVM | One seeded direction on the augmented graph, including the queue and block decision. |
| [`batch_pair.wbatch_loop_llvm`](proof/batch_llvm/Batch_Loop_W.thy) | timed LLVM | Retry both directions until a light direction wins or both are heavy. Return the decision and the successful budget. |
| [`batch_instance.wrecovery_llvm`](proof/batch_llvm/Batch_Replay_W.thy) | timed LLVM | Recover both traces and charge the loop and replay to the mass removed or, for a heavy ending, to the remaining mass. |
| [`band_ram.wvisit_llvm`](proof/batch_division/Batch_Visit_W.thy) | timed LLVM | Scan one target, skip it or update both rows and return the cut cursors or the two heavy traces. |
| [`band_ram.wapply_cut_llvm`](proof/batch_division/Batch_Store_W.thy) | timed LLVM | Update the active mask and remaining mass and save the light cut in its direction's buffer. |
| [`band_ram.wstage_llvm`](proof/batch_pass/Batch_Stage_W.thy) | timed LLVM | Starting with the exact and padded lists, select targets, test tolerance, run the conditional removal loop and release the table. |
| [`band_ram.wseed_end_llvm`](proof/batch_pass/Batch_Heavy_W.thy) | timed LLVM | Turn both traces of a heavy ending into three children and the five lists used by the merge. |
| [`band_ram.wtransition_llvm`](proof/batch_layout/Batch_Transition_W.thy) | timed LLVM | Keep an accepted node or free it and produce the sorted remainder for a heavy ending or restart. |
| [`band_ram.wwalk_llvm`](proof/batch_walk/Walk_Call.thy), [`walk_limit`](proof/batch_walk/Walk_Bill.thy) | timed LLVM | Traverse padded and exact children in order. Charge each level to the volume potential, including empty children. |
| [`band_ram.build_division_llvm`](proof/batch_build/Build_Division_W.thy), [`run_divisions_llvm`](proof/batch_build/Run_Divisions_W.thy) | timed LLVM | Construct a full division and run the stopping tests and retries on the actual remainders. |
| [`band_ram.make_pair_llvm`](proof/batch_pair/Make_Pair_W.thy) | timed LLVM | Construct the two merge nodes, the sorted remainder and its slot in the wide node. |
| [`pair_input_credits`](proof/batch_credits/Pair_Total.thy) | Sum over visited scales | Bound the construction credits in terms of the original graph. |
| [`batch_word_call.execute_pair_llvm`](proof/batch_join/Join_Run_W.thy) | timed LLVM | Execute both nodes given timed child calls. Transfer the inner labels at the saved slot and clean up on either exit. |
| [`join_real_bound`](proof/batch_accounting/Join_Overhead.thy), [`root_ticks_bound`](proof/batch_clock/Clock_Total.thy) | Recursive budget | Pay for all rows, including empty ones, and bound the clock for one correction. |
| [`band_ram.wassemble_wide_llvm`](proof/batch_wide/Batch_Wide_W.thy), [`skip_wide_slot`](proof/batch_wide/Batch_Dispatch.thy) | timed LLVM and layout | Pack the saved cuts around the remainder and identify the slot for the inner solution. |
| `deep_public_correct` | algorithm | The deep solver answers exactly on valid input, and its answer satisfies the contract. |
| `deep_all_scale_bills`, `deep_input_correction_charges` | algorithm | The charges of the visited scaling rounds, in terms of the compact graph and of the input. |
| [`band_public_correct`](proof/band/Band_Public.thy), [`band_all_scale_bills`](proof/band/Band_Cost.thy) | algorithm | The same two statements for the band solver `band_public`, with the charge of Theorem 1.2. |
| [`staged_public_correct`](proof/adaptive/Staged_Public.thy), [`all_scale_bills`](proof/adaptive/Staged_Cost.thy) | algorithm | The same for the staged solver of Appendix C. |
| [`rpublic_correct`](proof/ram/Public_RAM.thy), `public_bound_explicit` | unit-cost RAM | `rpublic` returns the value of `band_public` within `public_bound` steps. |
| `rpublic_mag`, `rpublic_word_ram` | unit-cost RAM | The bound on every stored number, and all four statements together. |
| [`public_below_duong`, `public_little_o_duong`](proof/ram/Public_Rate.thy) | unit-cost RAM | `public_bound` is below Duong's bound by a factor $\log\log n$, up to a constant, uniformly in $m$ and $W$. |
| `mikan_public_llvm`, `mikan_export_llvm`, `mikan_public_credit_bound` | LLVM code | The band solver in LLVM for any sufficient word width, the 1024-bit export for 64-bit inputs, and its instruction credits. |
| [`deep_public_fallback_llvm`, `deep_public_fallback_credits`](proof/deep_llvm/Deep_Front_W.thy) | LLVM code | On inputs small enough to force the band fallback, the same code returns the answer of `deep_public`. |
| [`wwide_pass_llvm`](proof/deep_llvm/Deep_Pass_W.thy), [`wdeep_candidate_bound_llvm`](proof/deep_llvm/Deep_Candidate_W.thy) | LLVM code | Two [parts of the deep recursion](proof/README.md#deep-split-refinement). A pass over $k$ saved centers in a region $P$ of volume $M$ costs at most $(125M+161)k+2+10\lvert P\rvert$ copies of a fixed credit vector. The decision at a restart center costs at most $(2\,\mathrm{SC}+342)(M+1)$ copies, where $\mathrm{SC}$ is the step factor of a radix search. |
| [`wwide_replay_llvm`](proof/deep_llvm/Deep_Replay_W.thy), [`replay_rate`](proof/deep_ram/Deep_Pass_Bill.thy) | LLVM code and aggregate charge | Including extraction of the sorted residual and restoration of the parent marks, a pass costs at most $(125M+161)k+5+14\lvert P\rvert$ copies of `Kwide_replay`. For $b\ge6$ and $M\ge 2^{4b}$ the allowances over all attempts in one call sum to at most $63M\sqrt L/(b^2\tau^4)$ copies. |
| [`rseek_result`](proof/deep_ram/Deep_Seek.thy), [`wseek_llvm`](proof/deep_llvm/Deep_Seek_W.thy), [`seek_rate`](proof/deep_ram/Deep_Seek_Bill.thy) | Restart search | Given the sorted residual, the traversal returns the first restart center or reports that all leaves meet the cutoff. For $b\ge6$ and the chosen exponent, the allowances over all attempts in one call sum to at most $49152(4\,\mathrm{SC}+840)M\sqrt L/(b\tau)$ copies of `Kseek`. The [per-attempt bound](proof/README.md#deep-split-refinement) assumes sufficient word width and workspace. The traversal discards the lists. |
| [`wlocate_llvm`, `locate_cases`, `locate_rate`](proof/deep_llvm/Deep_Locate_W.thy) | LLVM code and aggregate charge | Starting with the sorted parent array and saved centers, the program combines replay and restart search. It returns the parent marks, saved centers and wide-cut records. The sum of the two preceding allowances, in copies of `Klocate`, covers these operations under the same hypotheses. |
| [`wretry_llvm`, `decision_rate`](proof/deep_llvm/Deep_Retry_W.thy) | Saving a light center | For $k$ saved centers and parent volume $M$, releasing the last pass and inserting a new light center costs at most $k+7M+6$ copies of `Kretry`. The theorem assumes the light decision and its search records. |
| [`wturn_llvm`, `turn_rate`](proof/deep_llvm/Deep_Turn_W.thy) | One complete attempt | From the parent array and saved table, the machine identifies the same outcome as `deep_attempt`. It returns search records for a light center, a node for a heavy ending, or a flag for a completed division. The [sum of the allowances](proof/README.md#deep-split-refinement) includes a possible insertion after every attempt. |
| [`wlaunch_llvm`](proof/deep_llvm/Deep_Launch_W.thy), [`launch_word_credits`](proof/deep_llvm/Deep_Launch_Bill.thy) | All attempts in one region | Starting from a marked parent and a prepared workspace, the program allocates the table, handles every restart and releases the saved arrays. For the [specified radix parameters and word width](proof/README.md#deep-split-refinement), it uses $O(ML/(b\tau))$ instruction credits. |
| [`wgroup_lists_llvm`](proof/deep_llvm/Deep_Wide_Lists_W.thy), [`wprepare_llvm`](proof/deep_llvm/Deep_Prepare_W.thy) | From the marked parent to the wide lists | After the last attempt, the program either keeps the heavy node or produces the sorted core, padded child and peel of each wide cut. The combined bound is twice the loop allowance. |
| [`loop_input_credits`](proof/deep_llvm/Deep_Loop_Total.thy), [`prepare_input_credits`](proof/deep_llvm/Deep_Prepare_W.thy) | Sum over the deep call trees | The LLVM credit budgets for the loops and list preparation sum to $O((m+1)(\log n/\log\log n)^2\log(nW))$ over the scales visited by `deep_public`. A timed proof for the surrounding recursion remains open. |
| [`loop_input_fit`, `loop_call_context`](proof/deep_llvm/Deep_Loop_Fit.thy) | Word size for the retry loop | At every visited scale, $196+12\,\mathrm{bits}(n+m+2+U)$ bits suffice for the loop's numeric bounds. Here $U$ is the largest endpoint or absolute weight, or zero for an empty edge list. The caller supplies the [workspace and sorted parent](proof/README.md#deep-split-refinement). |
| [`wwide_rest_llvm`](proof/deep_llvm/Deep_Wide_Rest_W.thy), [`wpack_llvm`](proof/deep_llvm/Deep_Scatter_W.thy) | Wide merge | Separate instruction bounds cover extracting the sorted remainder, restoring the marks and filling the child and outer arrays in merge order. |
| [`residual_node_assembly`](proof/deep/Deep_Assembly.thy), [`wnumber_residual_llvm`](proof/deep_llvm/Deep_Number_W.thy) | Residual merge | The frontier and the ordered local lists determine the residual node. Given the sorted lists and a sufficient word width, numbering the outer array for $k$ children costs at most $k+1$ copies of `Knumber`. [This is at most $4R+2$ copies](proof/deep_llvm/Deep_Number_W.thy) for residual volume $R$, even with empty children. |
| `mikan_sparse_correct`, `mikan_dense_correct` | LLVM code | The two library entries, for every edge array, vertex count and source. |
| `mikan_sparse_ordered_correct` | LLVM code | Let $n\le m+1$. If no edge is a self-loop, no edge enters a vertex after an edge that leaves it, and every walk from the source has a weight that fits in 64 bits, `mikan_sparse` needs only `180m + 200` credits of each kind. |

The handwritten C++ reference solver is tested and has no formal proof.
[Section 12](paper/paper.pdf#page=39) explains the proof techniques, and
[Appendix B](paper/paper.pdf#page=56) maps the paper's statements to these
theorems. The [proof guide](proof/README.md#what-you-have-to-trust) lists
what you have to trust: the contract, Isabelle, the cost model and code
generator of Isabelle-LLVM, Clang and the runtime.

With the [proof toolchain](proof/README.md#build) installed, check all of it
from the repository root.

```sh
proof/build.sh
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
  propose an order in which to scan the edges. The [verified code](proof/entry/Hinted_Entry.thy)
  computes the answer, falling back to the full solver if the scans are
  inconclusive.

## What runs at practical sizes

The C++ reference uses the separate grids at mass 256 and above, with
$\tau=4$ for every graph that fits in the current implementation. Smaller
calls use the band split. The [tests](src/mikan.cpp) exercise both ways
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
