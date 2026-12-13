# Verified core

This directory holds Isabelle proofs that the shortest-path solver in the
`mikan` library is correct and runs in almost-linear time. Isabelle-LLVM with
Time generates the solver's code from the proofs and writes it to
`generated/mikan_entry.ll`. When the library is built with Clang, its public
functions run that code.

## Batched split with separate widths

[Section 11](../paper/paper.pdf#page=35) proves the word-RAM time
bound in Theorem 1.1. [Theorem 12.1](../paper/paper.pdf#page=39)
describes the corresponding HOL statements. Run both checks with

```sh
proof/build.sh Mikan_Batch_Total
```

* [Capped_Local](batch_capped/Capped_Local.thy) shows why stopping
  partway through a distance layer is safe. Only completed layers can
  determine a cut. [Capped_Budget](batch_capped/Capped_Budget.thy)
  bounds the sum of allowances at a split of mass $M$ by $60M$.
* [Capped_Division](batch_plan/Capped_Division.thy) identifies the
  padded children with the leaves of the computed division.
  [Flat_Charge](batch_charge/Flat_Charge.thy) bounds both the excess
  copies and the peel mass in terms of the final children's credit.
* [Grid_Trace](batch_retry/Grid_Trace.thy) includes discarded
  divisions. [Grid_Work](batch_shape/Grid_Work.thy) combines their
  allowances with the merges on the two grids. A heavy ending uses the
  wide peel width on the remaining vertices.
* [Grid_Public](batch_signed/Grid_Public.thy) proves `grid_public_correct`
  for the original edge list. [Grid_Input](batch_total/Grid_Input.thy)
  proves `grid_input_correction_charges` after summing the charges over
  the scales actually visited. With $k=2\,\mathrm{bits}(n)+4$, the
  input bound grows as $(1+\min(m,n^2))k\sqrt{k}(1+\mathrm{bits}(k))\log(nW)$.

The charge includes a budget of $O(b)$ per unit of search volume.
Check the corresponding LLVM components with

```sh
proof/build.sh Mikan_Batch_Gridwords Mikan_Batch_Vqsetup Mikan_Batch_Vball
```

* [Grid_Gate_W](batch_gridwords/Grid_Gate_W.thy) tests the bit length of
  the total volume before shifting. [Separate_Grids_W](batch_gridwords/Separate_Grids_W.thy)
  computes the four grids for the light and heavy cases.
* [Veb_Operations_W](batch_vops/Veb_Operations_W.thy) gives timed LLVM
  rules for the set of occupied keys. [Veb_Queue](batch_vqueue/Veb_Queue.thy)
  relates the tree, list heads and records to a multiset. The
  [setup proof](batch_vqsetup/Veb_Setup_W.thy) allows space for a
  temporary row of seed edges.
* [Veb_Drain_W](batch_vqword/Veb_Drain_W.thy) covers the leftover
  records when a search stops during a layer. For a budget $B$,
  `bsearch.wvsball_llvm` and `veb_search_total` in
  [Veb_Budget_W](batch_vball/Veb_Budget_W.thy) give a total of at most
  $394\,532\,b(B+1)$ instruction credits from an empty queue. The postcondition
  includes the layer guarantee and the restored empty queue.

The end-to-end LLVM proof still needs to account for the two-grid
recursion and the surrounding scaling algorithm. The older batched
LLVM results below use the common width.

## Batched split

[Section 10 of the paper](../paper/paper.pdf#page=31) gives the word-RAM
proof of Theorem 1.4 with a common width. The session below checks the
following parts of the argument. It depends on the existing deep solver.

```sh
proof/build.sh Mikan_Batch_Test
```

* [Batch_Frontier](batch/Batch_Frontier.thy) pairs exact leaves with
  padded children of the computed division. The stopping rule implies
  $\tau\,\mathrm{vol}(A) \le 4\Psi_{\rm res}+M$.
* [Batch_Removal](batch/Batch_Removal.thy) processes the surviving sets
  in order. A batch that continues removes more than a quarter of the
  current mass. [Batch_Seeds](batch/Batch_Seeds.thy) proves the heights
  and the weak diameter property. Its `batch_divisions` theorem bounds
  the division count, total mass and sum of band search allowances for
  the mathematical set search.
* [Batch_Blocks](batch/Batch_Blocks.thy) and
  [Batch_Decision](batch/Batch_Decision.thy) prove that a valid search
  either produces a cut with the required core, width, skin and peel,
  or certifies that both directions are heavy.
* [Batch_Parameters](batch/Batch_Parameters.thy) chooses the largest
  dyadic depth with $b\tau^2\le 4^b$. In
  [Batch_Charges](batch/Batch_Charges.thy), `batch_scale_price`
  proves the $O(VL^{15/8}/\sqrt b)$ rate for a tree satisfying the
  stated conservation and local charge hypotheses.
* [Batch_Output](batch/Batch_Output.thy) keeps cuts from earlier batches.
  [Batch_Heavy](batch/Batch_Heavy.thy) handles a heavy seed in the current
  remainder. [Batch_Kids](batch/Batch_Kids.thy) proves coverage, progress
  and conservation for the combined list of recursive calls.
* [Batch_Public](batch/Batch_Public.thy) proves `batch_public_correct`
  on signed edge lists, including negative-cycle detection and the
  reduction to reachable vertices. The public `deep_public` solver
  still uses individual restarts.

[Batch_Merges](batch/Batch_Merges.thy) and
[Batch_Node](batch/Batch_Node.thy) establish the local price on the
computed plans. [Batch_Tree](batch/Batch_Tree.thy) collapses the band
fallback at each small region into one leaf. [Batch_Correction](batch/Batch_Correction.thy)
accounts for dropping empty children and clipping each child's diameter.
[Batch_Scales](batch/Batch_Scales.thy) sums over the actual scaling rounds.
The theorem `batch_input_correction_charges` in
[Batch_Input_Bill](batch_ram/Batch_Input_Bill.thy) gives the bound in terms
of the original graph, including graphs with parallel arcs.

The counted setup in [Batch_Setup](batch_ram/Batch_Setup.thy) computes
$e=\lfloor(2b-\mathrm{bits}(b-1))/2\rfloor$ when $b\ge6$ and proves
$2^{2\tau}\le V$ before shifting. With the bit-length table available,
[`wbatch_setup_llvm`](batch_llvm/Batch_Setup_W.thy) allows 108 LLVM
credits for the 12 RAM steps when batching is enabled and 18 for the
two steps otherwise. The [wide grid](batch_llvm/Batch_Grid_W.thy)
uses another 12 steps and 48 credits.

For a wide cut the reader must retain the end mass of the accepted
block. If two directions finish in the same trial, this mass determines
which cut to take. The [reader proof](batch_ram/Batch_Reader.thy)
shows that the seed mass makes the growth cap automatic once the
zero layer is complete. [Batch_Prefix](batch_ram/Batch_Prefix.thy)
then proves that every reported block agrees with the full search.
On $q$ records [the LLVM reader](batch_llvm/Batch_Reader_W.thy) uses
at most $(98q+120)$ copies of the fixed cost vector `Kd`.

[Batch_Source](batch_ram/Batch_Source.thy) models a temporary source
with zero-cost arcs to the surviving seeds. The queue pays for that
row. The reader gives its record zero mass. [Batch_CSR](batch_ram/Batch_CSR.thy)
reserves two extra vertices. One is the new source. The other is
unreachable and owns the unused suffix of the source row, so previous
entries in that suffix cannot affect a new search.
[`seed_rows.wseed_install_llvm`](batch_llvm/Batch_Install_W.thy) updates
one direction in place for $j$ seeds in at most $j+7$ copies of
`Kseed_install`.
The [threshold theorem](batch_ram/Batch_Rank.thy)
shows that a budget $b$ for the original vertices suffices exactly when
the full chosen block has end mass at most $b$.
Given the augmented rows, valid workspace and the stated word bounds,
[`batch_probe.wprobe_llvm`](batch_llvm/Batch_Probe_W.thy) covers one
direction from the radix queue to the returned records, block and end mass.
For source mass $d_0$, its bound is $(179+15k+7h_c)(b+d_0+1)$ copies of
`Kbatch_probe`, where $k$ and $h_c$ are queue parameters.
In [Batch_Doubling](batch_ram/Batch_Doubling.thy),
`seed_pair.paired_charge` bounds the sum of both directions' budgets,
including failed attempts, by 16 times the removed mass for a light cut
and 8 times the current mass in all cases.

[`batch_pair.wbatch_loop_llvm`](batch_llvm/Batch_Loop_W.thy) implements
that decision loop. Let $q$ be the least common budget at which the
comparison succeeds and let $p=179+15k+7h_c$. The final budget lies
between $q$ and $2q$. The instruction bound for both directions and
all retries is $8q(4p+7)+1$ copies of `Kbatch_loop`. The proof uses $q$
to bound the work. The loop tests a retry bit and never computes $q$.
It frees both traces after each trial.

[`batch_instance.wrecovery_llvm`](batch_llvm/Batch_Replay_W.thy)
returns the decision and two fresh traces. For a light cut, let $a$
be twice the mass removed. Both searches repeat at the successful
budget. For a heavy ending, let $a$ be the current mass. Both searches
repeat at budget $a$ to recover all layers through $2D$. Including
the decision loop, the bound is $12a(4p+7)+2$ copies of `Kbatch_loop`.
[Batch_Instance](batch_ram/Batch_Instance.thy) derives the word bounds
and proves that this charge uses the original graph's masses.

The [target scan](batch_division/Batch_Intersect_W.thy) reads each exact
set $Z$ once. It copies the members in the current remainder $U$ to a
reusable array and sums the two masses. Its bound is $4\operatorname{vol}(Z)$
copies of `Ktarget`. Summed over the targets of every division of the
same region $X$, including skipped targets, these limits total at most
$16\operatorname{vol}(X)$.

[`band_ram.wvisit_llvm`](batch_division/Batch_Visit_W.thy) includes
the scan. A tie or a minority costs three further credits. A strict
majority costs $sa+39$ further credits, with $s=12(4p+7)+218$.
The latter bound includes installing the two rows, the decision and
replay, filtering out the temporary vertex, and computing the cut
cursors in the light case. A heavy result gives both prefix balls for
every radius through $2D$. These are copies of `Kvisit`.
The [sum of search limits](batch_llvm/Batch_Search_Cost_W.thy) bounds
the $sa+38$ portion by $(2s+76)\operatorname{vol}(X)$ over all actual
cuts and the optional heavy ending.

[`band_ram.wapply_cut_llvm`](batch_division/Batch_Store_W.thy) clears
the core, subtracts its mass and appends the trace and cursors to one
of two buffers. It uses at most the core mass plus six copies of
`Kwide_pass`. The buffers represent a single list of cuts filtered by
direction. These theorems assume allocated arrays of the specified
sizes and a valid queue workspace.

### From a completed division to the next remainder

[`wtable_volume_llvm`](batch_pass/Batch_Table_Bill.thy) pairs child
$i$ with entry $2i$ of the outer array. The odd entries are peels.
The loop keeps the arrays available for the merge, copies qualifying
exact lists into the target table and computes their total mass $C$.
Its allowance is $84R+21$ copies of `Kchoose` for initial remainder
mass $R$, including the work for empty children.

[`wtolerate_llvm`](batch_pass/Batch_Tolerate_W.thy) compares $C$ to
$R$ divided by two and $M$ divided by $\tau$, rounding down both
quotients. Either comparison accepts equality. Otherwise
[`wremove_llvm`](batch_pass/Batch_Pass_W.thy) visits the targets in
order. After a heavy result it reads no more targets. The bound
$(2s+58)R+1$ includes the stop-bit checks for those unused entries.

[`band_ram.wstage_llvm`](batch_pass/Batch_Stage_W.thy) combines these
steps and releases the temporary table. It takes a completed division
and the prepared workspace. Its bound is $(2s+143)R+32$ copies of
`Kstage`. On the sequence of divisions of one call,
`all_stage_limits` bounds the sum of these limits by
$4(2s+143)M+32(1+3e)$, where $\tau=2^e$. The corresponding epoch
allowances sum to at most $72M$ and there are at most $4M$ targets.

Given a heavy ending and the sorted remainder,
[`wseed_end_llvm`](batch_pass/Batch_Heavy_W.thy) consumes the two
traces and constructs the node in at most $316R'+280$ copies of
`Kseed_end`, where $R'$ is the mass still active. The
[proof of the node equality](batch_pass/Batch_Heavy_View.thy)
includes the order of the padded children and tagged merge pieces.

### Successive divisions and the wide merge

The [array pairing proof](batch_layout/Batch_Pairing.thy) derives the
target table's input from a sorted, fully occupied division. In particular,
outer slot $2i$ holds the exact leaf for padded child $i$. This argument
uses the order of the leaves, so it also covers equal or empty sets.
[`wtransition_llvm`](batch_layout/Batch_Transition_W.thy) includes the
table and the removal pass. It keeps an accepted node. Otherwise it
releases both tables, filters the old domain by the new mask and either
constructs the heavy node or requests another division. The bound is
$(2s+473)R+321$ copies of `Ktransition`.

### Building both merge nodes

The [local split](batch_local/Local_Split_W.thy) searches the padded
domain. Its [expansion](batch_splice/Expand_W.thy) clips each outer
list to the inherited exact domain. The [traversal loop](batch_traverse/Splice_Bill.thy)
passes even row $2i$ to child $i$ and appends each odd row directly.
The recursive [LLVM theorem](batch_walk/Walk_Call.thy) keeps the two
output cursors, search clock and input ownership in the invariant.

For a remainder of mass $R$, we reserve $8R+1$ slots in each output
array. [Trimming and numbering](batch_output/Finish_Walk_W.thy) move
only row headers. An empty child still needs 16 credits. A nonempty
split of mass $a$ has at most $4a$ children, so a reserve of $64a$
covers their fixed costs. The [level bound](batch_walk/Walk_Bill.thy)
sums the remaining costs using $\Phi$. Write

$$
F=(4(53+15k+7h_c)+840)(26\gamma+36)+\gamma+195,\qquad
q_{\rm div}=2(8\tau+1)F+78.
$$

[One complete division](batch_build/Build_Division_W.thy) costs at
most $q_{\rm div}R+47$ credits. [`run_divisions_llvm`](batch_build/Run_Divisions_W.thy)
instantiates the [driver](batch_driver/Batch_Driver_Bill.thy) with
this routine. The actual remainders have total mass at most $4M$,
and there are at most $1+3e$ of them. The loop therefore costs at most

$$
4(q_{\rm div}+2s+473)M + 369(1+3e) + 1
$$

copies of `Kdriver Kbuild_division`. The [loop invariant](batch_driver/Batch_Chain_W.thy)
tracks two search clocks and the chronological list of cuts across
restarts.

[`wassemble_wide_llvm`](batch_wide/Batch_Wide_W.thy) takes the
stored cuts, final mask, parent array and grid parameters. Each light
trace has at most 16 records per unit of removed mass. Each record
can contribute to three lists. The [entry bound](batch_wide/Batch_Order.thy)
of $48M$ pays for distributing the lists in two scans of the parent.
With capacity $4M$ per direction, assembly takes at most $206M+38$
copies of `Kassemble`. The [array equality](batch_wide/Batch_Packed.thy)
and [dispatch proof](batch_wide/Batch_Dispatch.thy) identify the wide
node and show that skipping the middle child gives exactly the
recursive requests in the specified order.

[`make_pair_llvm`](batch_pair/Make_Pair_W.thy) joins the loop and
wide-node assembly. Starting with a sorted domain, graph and grid
data, and initialized workspaces, it adds $222M+48$ to the loop
allowance in units of `Kmake_pair`. This includes copying the parent,
allocating both buffers and clearing the active mask.

[Construction credits](batch_credits/Pair_Total.thy) sum over all
internal calls at the scales visited, including a possible failed
scale. The bound uses the original vertex and edge counts.

### Using the inner answer in the wide merge

[The node executor](batch_merge/Execute_Node_W.thy) takes a callback
with an individual cost bound for each child. [The slot invariant](batch_reuse/Reuse_Slot.thy)
keeps the inner labels available up to the designated index. At that
index the loop hands them to the child table and keeps an empty array.
If the loop stops earlier, cleanup frees the saved labels instead.

[The two-node theorem](batch_join/Join_Run_W.thy) proves agreement with
the abstract execution and charges one recursive call per request.
It includes the branch that discards the entire wide node when the
inner merge fails. The [accounting proof](batch_accounting/Join_Overhead.thy)
bounds the merge overhead plus the number of child requests by 256
times the abstract node bill. Counting requests separately pays for
calls on empty domains that the correction tree filters out.

[The recursive clock](batch_clock/Clock_Split.thy) allocates time to
construction, the two merges, the remaining children and the band
fallback. For a correction on a graph of volume $V$,
[`root_ticks_bound`](batch_clock/Clock_Total.thy) gives a budget of at
most $4096\,\mathrm{batch\_bill}(V)+256$. The [cutoff and band call](batch_fallback/Batch_Leaf.thy) and the
[initial trial](batch_test/Batch_Test_W.thy) have timed refinements.
The timed proof still needs to instantiate the callback with the recursive solver and cover
initialization, scaling and the public entry.

## Public Band solver refinement

The `Mikan_LLVM` session completes the word-RAM development
in Isabelle-LLVM with Time. In [Mikan_W.thy](mikan_llvm/Mikan_W.thy),
`mikan_public_llvm` relates the concrete public machine to the counted
`rpublic` program under its explicit word-width bound. The
`mikan_public_credit_bound` theorem transfers the counted running-time
bound to a fixed LLVM credit vector, and `mikan_public_observe` identifies
the public result and its tag. The 1024-bit `mikan_export_llvm` theorem
covers 64-bit endpoints and signed 64-bit weights, including inputs
rejected by the endpoint and source checks.

The standalone export runs Mikan's two-level merge. The C++ library links
the baseline solver in `generated/mikan_entry.ll`, which merges once per split.

### Export and run the public Band solver

From the repository root, use the pinned Isabelle and a 64-bit Clang
toolchain with LLVM IR support. The export can take tens of minutes.

```sh
proof/build.sh Mikan_LLVM
bash proof/mikan_llvm/export.sh
bash proof/mikan_llvm/native/link_cli.sh
printf '3 2 0\n0 1 -2\n1 2 3\n' | tools/mikan-llvm/mikan_verified_cli
python3 proof/mikan_llvm/native/check_cli.py tools/mikan-llvm/mikan_verified_cli --random 20
```

The example prints `0 -2 1`. Input starts with vertex count, edge count,
and source. Each following row is a tail, head, and signed 64-bit weight.
The executable prints one exact distance per vertex (`inf` for an
unreachable vertex), `invalid`, or `negative cycle`. Distances are not
narrowed to 64 bits. The exported IR and executable go into
`tools/mikan-llvm/`, separate from the existing library's generated IR.

The theorem is about the Isabelle-LLVM with Time program and its abstract
instruction credits. The export audits its code equations for oracle
dependencies. The native backend range-checks wide allocation counts
before calling the 64-bit allocator. `mikan_alloc_roundtrip_exact` proves
that the narrowing preserves abstract allocation, including its cost,
when the check passes. `mikan_alloc_checked_cost` accounts for the four
extra shallow LLVM operations in the check. The native allocator rejects
unaddressable objects and aborts on allocation failure. The exporter's
lowering, Clang, the allocator, and the command-line adapter are outside
the Isabelle theorem, as is the native instruction count.

## Deep split refinement

The deep solver has two unconditional results in
[Deep_Scale_Bill](deep/Deep_Scale_Bill.thy). The theorem
`deep_public_correct` proves correctness on the original edge list.
The theorem `deep_all_scale_bills` bounds the total charges of the
corrections visited during scaling, including failed attempts.
[Deep_Input_Bill](deep_ram/Deep_Input_Bill.thy) transfers this bound
to the original vertex count, edge count and negative weight bound.
The proof uses at most $\min(m,n^2)$ compact arcs. Since compaction
can shrink the denominator as well as the numerator, it first proves
that the whole ratio $L/b$ is nondecreasing in the volume.

The timed refinements currently cover the following operations.

| Operation | Checked result |
|---|---|
| [Restart exponent](deep_ram/Deep_Choice.thy) | For $b\ge6$, test the two largest of three possible exponents using the bit-length table. The procedure uses 18 counted steps. Its [LLVM budget](deep_llvm/Deep_Choice_W.thy) is 126 credits. |
| [Setup and region test](deep_llvm/Deep_Setup_W.thy) | Given the table, setup costs 25 counted steps and at most 175 credits when $b\ge6$, including exponent selection. Otherwise it costs two steps and at most 14 credits. Testing a region of $q$ distinct vertices takes $2q+2$ steps, with a fixed credit vector per step. |
| [One direction at a restart center](deep_ram/Deep_Probe.thy) | On a marked region of volume $M$, search to radius $8D$ and test whether the prefix through $7D$ has weight at most $\lfloor M/4\rfloor$. The [LLVM bound](deep_llvm/Deep_Probe_W.thy) is $((\mathrm{SC}+6)(M+1)+2)$ copies of the fixed vector `Kdeep_probe`, where $\mathrm{SC}$ is the radix search step factor. |
| [Heavy ending](deep_ram/Deep_Rebase.thy) | Given two search arrays of lengths $p$ and $q$ and a sorted region of $s$ vertices, form the heavy split and clear both scratch arrays. The [LLVM bound](deep_llvm/Deep_Rebase_W.thy) is $68s+131(p+q)+283$ copies of `Kdeep_ending`. The two searches have separate budgets. |
| [Decision at a restart center](deep_ram/Deep_Candidate.thy) | Given a marked region, its sorted vertex list and a candidate vertex, the [machine program](deep_llvm/Deep_Candidate_W.thy) uses at most $(2\,\mathrm{SC}+342)(M+1)$ copies of `Kcandidate`. This includes the searches, tests and any heavy ending. |
| [Wide grid](deep_ram/Deep_Wide_Grid.thy) | Given $L,b,e,\tau$ and $D$, computing $\gamma$, the block count, the denominator and the peel width takes 12 RAM steps and at most [48 LLVM credits](deep_llvm/Deep_Wide_Grid_W.thy). |
| [Wide-cut reader](deep_ram/Deep_Reader.thy) | On $q$ filtered records with translated distances, the [machine scan](deep_llvm/Deep_Reader_W.thy) costs at most $116q+145$ copies of the fixed instruction vector `Kwide_read`. The bound assumes the grid and table are available. |
| [Visit to a saved center](deep_ram/Deep_Saved.thy) | With the grid, table, restart limit and translated array available, [`wsaved_visit_llvm`](deep_llvm/Deep_Saved_W.thy) allows $125q+153$ copies of `Kwide_visit` for $q$ saved records. This includes filtering, the skip test and the wide-cut reader. |
| [Pass over all saved centers](deep_ram/Deep_Pass.thy) | For $k$ saved centers in $P$ of volume $M$, [`wwide_pass_llvm`](deep_llvm/Deep_Pass_W.thy) allows $(125M+161)k+2+10\lvert P\rvert$ copies of `Kwide_pass`. It returns the marks and volume of the residual region, restores the input table and fills one output slot per center. |
| [Extracting the residual](deep_ram/Deep_Replay.thy) | [`wwide_replay_llvm`](deep_llvm/Deep_Replay_W.thy) includes the pass, filtering the sorted parent array and restoring the parent marks. Its budget is $(125M+161)k+5+14\lvert P\rvert$ copies of `Kwide_replay`. |
| [Restart search](deep_ram/Deep_Seek.thy) | [`wseek_llvm`](deep_llvm/Deep_Seek_W.thy) consumes the sorted residual array, returns the first restart center if there is one, and restores the workspace invariant. Its allowance is $12S$ copies of `Kseek`, with $S$ defined below. |
| [Storing a light center](deep_llvm/Deep_Retry_W.thy) | `wretry_llvm` frees the records of the last pass and adds the new center to the saved table in at most $k+7M+6$ copies of `Kretry`. |
| [One complete attempt](deep_llvm/Deep_Turn_W.thy) | `wturn_llvm` includes replay, residual search and the decision at any reported center. The result identifies which branch of `deep_attempt` to take and returns the workspace. |
| [All attempts in one region](deep_llvm/Deep_Launch_W.thy) | `wlaunch_llvm` starts with a marked parent and the search workspace. It allocates the table, repeats the attempts, frees the saved arrays and returns the final pass. The [loop bound](deep_llvm/Deep_Launch_Bill.thy) includes the cost of the radix queue. |
| [Preparing the wide lists](deep_llvm/Deep_Prepare_W.thy) | `wprepare_llvm` includes all attempts and returns either a heavy node or the two groups of sorted lists. The bound is twice the loop allowance. |
| [Recovering the remainder](deep_llvm/Deep_Wide_Rest_W.thy) | Given both groups of lists for $j$ saved centers, `wwide_rest_llvm` restores the parent marks and returns three sorted copies of the remainder in at most $j(3\lvert P\rvert+5)+6\lvert P\rvert+9$ copies of `Kwide_replay`. |
| [Filling the wide arrays](deep_llvm/Deep_Scatter_W.thy) | `wpack_llvm` writes the two groups from opposite ends, including the child tags, and places the residual between them. For $h$ live cuts it allows $4h+14$ copies of `Kshape0`. |
| [Numbering a residual merge](deep_ram/Deep_Number.thy) | Given the $2k-1$ sorted outer lists for $k$ children with initially zero tags, the loop takes $8k+1$ RAM steps. [`wnumber_residual_llvm`](deep_llvm/Deep_Number_W.thy) allows $k+1$ copies of `Knumber`, including the loop exit. |
| [Small region inside a deep call](deep_ram/Deep_Region.thy) | The scan, branch and all recursive band calls fit the charge for a single leaf, up to the stated constants. [Deep_Region_W](deep_llvm/Deep_Region_W.thy) gives the LLVM triple for that subtree under explicit workspace and width conditions. |
| [Whole compact graph](deep_llvm/Deep_Fallback_W.thy) | If the compact graph has $b<6$, the existing band core returns the deep solver's answer with the corresponding instruction bound. |

The search result retains the settled records. The proof shows agreement
with the abstract ball and its weight at every radius up to $8D$. It
also proves that the queue is empty and the workspace can be reused.
[Deep_Grid](deep_ram/Deep_Grid.thy) shows that the search key fits the
existing radix width and twice the band bound covers the search constants.
[Deep_Records](deep_ram/Deep_Records.thy) bounds the length and total
mass of each record array by the region volume and transfers the
arithmetic bounds to the new grid. To reuse the band scan, the machine
replaces each distance $k$ by $\max(0,k-6D)$ in place. The prefix
at radius $r\ge 0$ now equals the original prefix at $6D+r$, even when
several distances become zero. The scan from $D$ to $2D$ therefore
constructs the heavy ending from $7D$ to $8D$.

`candidate_in_attempt` relates the result to `deep_attempt` when the
division has identified an oversized piece and its center. The routine
checks the forward direction first. If that side is light, it skips the
backward search. The proof of `records_after_filter` shows why a stored
array can be used again after some vertices have been removed.

The band reader uses the region volume $M$ in two places. It looks up
the deficit relative to $M$, and it can stop at a block of mass at
least $\lceil M/8\rceil$. A wide cut uses the same deficit. It needs
the first block that passes the growth test. We reuse the reader with
the early exit set to $M+1$, which no prefix can reach. Two counted
operations set this threshold. The [proof in the original distance
coordinates](deep_ram/Deep_Wide_Bridge.thy) uses the lower bound on
the chosen index to show that translating the records preserves the
lower edge of the peel.

Translation changes only the distance, so it commutes with filtering by
vertex. The [visit](deep_ram/Deep_Visit.thy) reads a translated array
without modifying it. It copies the surviving records in order. Those
with key zero are exactly the surviving vertices within $6D$. The
[skip test](deep_ram/Deep_Select.thy) compares their mass with
$\lfloor M/2^\tau\rfloor$, avoiding a product that could exceed $M$.
On a cut, `saved_visit` identifies the first two prefixes with the
removed core and the padded child. The difference of two more prefixes
is the peel. The theorem covers both search directions.

[Deep_Wide_Reads](deep_ram/Deep_Wide_Reads.thy) bounds the number of
block and shell tests together by $q+2$ on a filtered list of $q$
records. The cursor accounting gives at most $99p+44$ units for a scan
of a stored list of length $p$. With $A$ attempts, at most $A(A-1)/2$
old lists are visited. These are bounds on the scan model. For the
counted implementation, `saved_retry_budget` applies the same triangular
sum to an allowance of $125M+153$ per visit, since $p\le M$.

A [pass](deep_ram/Deep_Pass.thy) processes the saved centers from
newest to oldest. The live records of each search contain distinct
vertices. Unmarking a prefix of length $j$ therefore reduces the size
of the active set by exactly $j$. Summing these decreases bounds the
unmarking work by $10|P|+k$ steps over all $k$ visits in a pass.
`saved_pass_result` identifies the final marks with `attempt_region`
and every output record with the corresponding cut or skip.

The [pass budget](deep_ram/Deep_Pass_Bill.thy) includes the LLVM
loop and output allocation. For $b\ge6$ and $M\ge 2^{4b}$, put
$A=2^\tau$. At most $A$ attempts visit at most $A(A-1)/2$ old lists
in total. Since $|P|\le M$ and $M\ge161$, summing the budget above
gives at most $63MA^2$ copies of `Kwide_pass`. Squaring the restart
inequality $A\tau^2b\le 4^b$ gives the bound
$63M\sqrt L/(b^2\tau^4)$ in `pass_rate`.

The residual division needs a sorted vertex array. Filtering the parent
array preserves its order, and marking the parent again restores the
input for a new search or a retry. The two scans add $4|P|+3$ units
per attempt. The theorem `replay_rate` gives the same upper bound for
the sum in units of `Kwide_replay`, a vector that also covers these
scans. Both sums use the abstract sequence of attempts and exclude
the divisions and new searches.

The [restart search](deep_llvm/Deep_Seek_W.thy) visits the residual
tree in child order. It compares each child's volume with
$\lfloor M/2^\tau\rfloor$. It splits an oversized child with no center
and reports the center of an oversized tagged child. The [test](deep_ram/Deep_Route.thy)
needs neither a stored depth nor a product of the volume with $2^\tau$.
After $j$ untagged edges, a region of volume $v$ satisfies
$8^j v\le 7^j M$. At $j=8\tau$ this rules out another split.
The [loop](deep_llvm/Deep_Seek_Loop.thy) processes all siblings, keeping
the first answer and freeing each array as it finishes with it. The
[local split](deep_ram/Deep_Branch.thy) returns the center and children
from the same cuts.

For residual volume $R$, put $H=4\,\mathrm{SC}+840$ and
$F=H(26\gamma+36)$. The RAM allowance in `rseek_result` is

$$S=2((72\tau+23)R+6)+9\tau R F.$$

The first term pays for traversal, including empty children. The second
pays for splitting internal nodes, whose volumes sum to at most $9\tau R$.
The LLVM theorem assumes a valid workspace with epoch plus $S$ at most
the RAM bound $B$, the table and mass array bounds, and room for
$(B+8)^3$ and $2^r$ in the signed natural representation. It returns
the decision and workspace. A successful division still needs its
lists for the merge.

For $b\ge6$ and the exponent chosen by `deep_exponent`, each attempt costs at
most $49152H\,4^b\tau M$ copies of `Kseek`, since $R\le M$ and
$M\ge 1$. Applying $A\tau^2 b\le 4^b$ to the sum over at most $A$
attempts gives $49152HM\sqrt L/(b\tau)$ copies in
[`seek_rate`](deep_ram/Deep_Seek_Bill.thy). This counts the search
for a center. The test at that center uses the full parent region.

[`wlocate_llvm`](deep_llvm/Deep_Locate_W.thy) composes replay and search.
It passes the sorted residual directly to the traversal. The graph is
stored once. The traversal has two scratch arrays for marking vertices,
leaving the parent marks available for the next center test. If the
search reports a vertex, `locate_cases` proves that it belongs to $P$
and that the abstract division reports the same vertex. Otherwise the
abstract attempt finishes with the residual frontier. The machine
retains the wide-cut records and the saved arrays. The allowance is
the sum of the replay allowance and $12S$ in copies of `Klocate`.
The theorem `locate_rate` adds the two bounds over the same sequence
of attempts, assuming $b\ge 6$, the chosen exponent and $M\ge 2^{4b}$.

A [retry](deep_llvm/Deep_Retry_W.thy) starts with a light decision and
its search records. Suppose the last $k$ slots of an array of length
$A$ hold the saved centers. The program frees the $k$ filtered arrays,
subtracts $6D$ from the new keys with a lower limit of zero and writes
the new center into slot $A-k-1$. No older array moves. The proof of
`saved_strict` applies the packing bound after the insertion, giving
$k+1<A$. Thus this slot is available and the next pass still has room
to run. Also $A\le4^b\le\gamma\le B$, so the array length fits at the
same word width. With $q$ new records the allowance is $k+7q+6$ copies
of `Kretry`, and $q\le M$.

The [three-way decision](deep_llvm/Deep_Judge_W.thy) tests the center
if the division found one. A light decision returns the records needed
for a retry, a heavy decision returns the merge node, and a completed
division leaves both results empty. The theorem `decision_rate` allows
one branch, one test and one insertion per attempt, even on the final
attempt. Put $C=2\,\mathrm{SC}+342$. Under the assumptions of
`locate_rate`, we have $k\le M$ and $7\le M$, so the sum is at most

$$A(2C+9)M\le (2C+9)M\,4^b/(b\tau^2).$$

The [combined attempt](deep_llvm/Deep_Turn_W.thy) takes at most

$$ (125M+161)k + 5 + 14|P| + 12S + C(M+1)+1 $$

copies of `Kturn`. It needs room for the workspace epoch to increase by
$S+2$. The output agrees with the corresponding branch of `deep_attempt`
and preserves the parent marks, saved arrays and wide-cut records.
The theorem `turn_rate` adds the bounds of `locate_rate` and
`decision_rate` for the abstract sequence of attempts. It sums scalar
allowances for the attempt and insertion, whose fixed vectors are
`Kturn` and `Kretry`. It excludes loop control and final cleanup.
On exit, `wclear_saved_llvm` releases a suffix of $k$ saved arrays
for $k+1$ copies of `Kouter_drop`.

The [retry loop](deep_llvm/Deep_Driver_W.thy) uses the number of
empty slots $A-k$ as its termination measure. A light decision consumes
one slot. The strict packing bound rules out reaching zero. Thus the
first attempt that does not save a center ends the loop with the same
result as `deep_attempts`. The output retains the final pass, including
one direction bit per center. This bit determines which child comes
first after the saved arrays have been freed.

The [entry for one region](deep_llvm/Deep_Launch_W.thy) allocates
the empty table and runs this loop. Under the hypotheses of `turn_rate`,
the first attempt already has at least $A+1$ units available for the
table allocation. Twice the sum in `turn_rate` covers all calls,
branches and cleanup, in copies of `Klaunch`. Write $H=4\,\mathrm{SC}+840$
and $q=2^{4b}=\sqrt L$. When $H\le Q(1+q)$, this gives

$$ 2\left(\frac{63Mq}{b^2\tau^4}
  + \frac{49152HMq}{b\tau}
  + \frac{(2C+9)M\,4^b}{b\tau^2}\right)
  \le \frac{FML}{b\tau},\qquad F=126+196612Q. $$

The [arithmetic proof](deep_llvm/Deep_Launch_Bill.thy) uses $2C+9\le H$,
$H\le 2Qq$ and $4^b\le q$. For radix keys of $w\le L$ bits, taking
$\lfloor\sqrt w\rfloor+1$ digits of that many bits gives $Q=1270$.
The instruction bound counts copies of a fixed vector. The scalar
bound multiplies this count by the sum of its entries.

The [loop at a call of the correction](deep_llvm/Deep_Loop_W.thy)
uses the stored CSR arrays, bit table and queue of the band solver.
Let $\ell$ be the machine word width, $r$ the radix digit width and
$B$ satisfy the band's `BC` range invariant. The theorem `wloop_llvm`
requires $(4B+8)^3,2^r<\mathrm{max\_snat}(\ell)$, a table covering
the volume bound, the marked parent in sorted order and a valid search
workspace. The workspace epoch plus $\lfloor FML/(b\tau)\rfloor$ must
fit under $4B$. The code does not store this allowance. The theorem
`shape` connects the loop result to `deep_shape_at`.

The [call-tree proof](deep/Deep_Correction_Bill.thy) charges only
internal calls for this loop. It uses the same mass and diameter
inequalities as `deep_correction_bill`. In particular, an internal
call earns at least $M/8$ in child credits. Summing over the tree
and using $b\le3\tau$ gives $72F\,\mathrm{vol}(V)L^2/b^2$ per
correction. [`deep_all_loop_bills`](deep/Deep_Scale_Bill.thy)
sums these allowances over the scales that the mathematical solver
visits. [`deep_input_loop_charges`](deep_ram/Deep_Input_Bill.thy)
expresses the result in terms of the original input.

[`loop_input_credits`](deep_llvm/Deep_Loop_Total.thy) sums the scalar
LLVM budgets of `wloop_llvm` over those same trees. The theorem
`loop_internal` checks a subtle point. Removing empty requests from
the tree cannot turn a call that ran the loop into a leaf. The children
cover at least the mass of their nonempty parent. The theorem
`loop_epoch_bound` also shows that the sum of the epoch allowances of
the loops in one correction fits the band solver's bound `Ab`.

[Theorem `loop_input_fit`](deep_llvm/Deep_Loop_Fit.thy) gives a sufficient
word width for these numeric bounds on the compact graph. Put
$S=n+m+2+\operatorname{mag}(A)$, where $\operatorname{mag}(A)$ is the
largest endpoint or absolute weight in the input edge list, or zero
for an empty list. Take $B=2^{62}S^4$. With
$\ell\ge196+12\,\mathrm{bits}(S)$ the cubic bound and the radix bound
above hold at every visited scale, and the loops together use at most
$B$ of the epoch allowance per correction. Theorem `loop_call_context`
establishes the graph and diameter assumptions at each internal call.
The surrounding recursion must still supply the sorted parent, marks
and workspace and account for epoch increases outside the loop.

On a heavy ending, [`wprepare_llvm`](deep_llvm/Deep_Prepare_W.thy)
keeps the node and frees the final pass. Otherwise
[`wgroup_llvm`](deep_llvm/Deep_Group_W.thy) discards the records of
skipped centers and separates the remaining cuts by direction. Within
each group, the cuts stay in encounter order. [`pass_order`](deep_ram/Deep_Arrange.thy)
shows how to read the two groups in merge order. Read the first group
forwards, then the residual, then the second group backwards. In the
outer array this reversal also reverses each core and peel pair.

For each direction, record at vertex $v$ the indices of the lists
containing $v$. Scanning the sorted parent once now gives a sorted
array for each core, padded child and peel. The two scans reuse the
same buckets and return them empty. For $j$ saved centers, including
those skipped, [`wgroup_lists_llvm`](deep_llvm/Deep_Wide_Lists_W.thy)
allows $6j|P|+26j+20|P|+15$ copies of `Kwide_replay`. The lemma
`group_list_rate` bounds this count by $35M4^b/(b\tau^2)$. Including
the branch, either ending fits one more loop allowance, with no further
epoch increase. [`prepare_input_credits`](deep_llvm/Deep_Prepare_W.thy)
therefore bounds the combined credits over the same trees by twice
the bound in `loop_input_credits`.

The [local split](deep/Deep_Local_Cuts.thy) records the cuts of the
winning side. A heavy center replaces all earlier light cuts. In that
case the two search lists also determine the pieces at every narrower
peel width. This matters because a whole residual division uses one
common width. For a successful division with $b\ge6$,
[`residual_node_assembly`](deep/Deep_Assembly.thy) recovers the complete residual
node from lists. A frontier entry with a center gets parameter
$\lfloor d/2\rfloor$. The other entries keep $d$. The outer list
alternates exact leaves and bands, including empty bands. Each local
list is intersected with the exact set inherited from its parent.
The formal equality includes the order of the lists, the child
indices and the round limits.

Even an empty child needs an array slot. A light pad contains its
center, and removing a core of mass less than one eighth of the parent
cannot empty a side of mass greater than three quarters. A heavy split
may have two empty sides. Its nonempty middle child is terminal, so we
can charge both slots to that child. For residual volume $R$ the
frontier mass is at most $143R/128$. Counting the root separately if
it is empty gives $128k\le429R+128\,\mathbf 1_{R=0}$ in
[`residual_child_count`](deep/Deep_Slots.thy).

For $k$ padded children there are $k$ exact lists and $k-1$ intervening
bands. Slot $2i$ receives tag $i+1$, using zero-based array indices.
A band keeps tag zero. The loop extracts and restores the vertex array
at each even slot without traversing it. The LLVM theorem assumes that
2 and the outer array length fit the signed natural representation.
It proves that the numbered node has the required sorted lists and
decodes to `residual_band_node`. The theorem
[`wnumber_volume_llvm`](deep_llvm/Deep_Number_W.thy) derives the
length bound from the existing `bconst` assumption and a word large
enough for that bound. Its allowance is $4R+2$ copies of `Knumber`.
Neither bound includes construction of the input lists.

The [RAM audits](deep_ram/Deep_Audit.thy) check flat steps and array
ownership. The checks share an index of definitional equations within
the same Isabelle theory. Each traverses the program independently
and indexes the constructors for all case operators once at the start.
A lock protects their mutable tables during parallel builds. The
ownership audit keeps the terms that describe reads and writes and
formats them only when reporting a conflict.

The public theorems [`deep_public_fallback_llvm` and
`deep_public_fallback_credits`](deep_llvm/Deep_Front_W.thy) require
[`fallback_input n m`](deep_ram/Deep_Front.thy). This means that
even the volume upper bound $3\min(m,n^2)+1$ has $b<6$. The graph
therefore uses the band solver throughout. A sufficient word width is
$190 + 12\,\mathrm{bits}(n+m+U+2)$, where $U$ is the largest endpoint
or absolute weight in the input, or zero on empty input. The credit
bound assumes valid input.

For general inputs, the timed refinement still needs to assemble the
wide node from its arrays, construct the residual node and compose the
recursive calls and merges with scaling and the public entry.

## One shortest-path contract

[`SSSP_Spec.thy`](spec/SSSP_Spec.thy) imports only `Main`. Its predicate
`correct_shortest_paths` specifies negative cycles, overflow, and the label
for each vertex. The C++ entry points use `fits_signed_64_bits` for the
distance range. In the unbounded solver every integer fits.

Dense results supply the labels directly. For sparse results,
`correct_sparse_encoding` checks that the vertex IDs are sorted, distinct,
and in range. It then looks up each vertex in the entries and applies the
same contract. An absent ID gives `None`. This lookup is a mathematical
description of the answer. The sparse implementation only stores reachable
vertices.

```sh
proof/build.sh Mikan_Spec
```

## What is proved

[`entry/Entry.thy`](entry/Entry.thy) ends with two theorems,
`mikan_sparse_correct` and `mikan_dense_correct`. Each one is a Hoare triple
about a generated function, `mikan_sparse` or `mikan_dense`. Neither theorem has
a premise, so both hold for every edge array, vertex count and source.

Each function checks its input first. If a check fails, it returns one of
these statuses and no labels:

| Status | Failed check |
|---|---|
| 3 | The source is not a vertex. |
| 4 | An edge endpoint is not a vertex. |
| 5 | There are 2^50 edges or more. |

Otherwise it returns the answer that the contract in
[`spec/SSSP_Spec.thy`](spec/SSSP_Spec.thy) requires:

| Status | Answer |
|---|---|
| 0 | The distances. `mikan_sparse` returns the reachable vertices in increasing order, each with its distance. `mikan_dense` returns one label per vertex. |
| 1 | The source reaches a negative cycle. |
| 2 | Some shortest distance does not fit in a signed 64-bit integer. |
| 6 | `mikan_dense` only: the distances exist, but there are 2^63 vertices or more, too many to return. |

If the source reaches a negative cycle, the answer is 1 even when a distance
would also overflow. A failed allocation aborts the process, so it can never
produce a wrong answer.

## Running time

Isabelle-LLVM with Time charges every LLVM instruction one credit of its own
kind. There are 37 kinds, and allocating n elements costs n. The precondition
of each theorem hands the function a fixed number of credits of every kind,
and the run cannot spend more. For m edges and n vertices:

- `mikan_sparse` gets `solve_total m + 180m + 200` credits of each kind.
- `mikan_dense` gets `solve_total m + 119m + 24n + 100` credits of each kind.
- When the input-order passes certify the distances, `mikan_sparse` needs only
  `180m + 200` (`mikan_sparse_probe_correct`). This covers every DAG with
  n ≤ m + 1 in which no edge enters a vertex after an edge that leaves it and
  every walk from the source has a weight that fits in a signed 64-bit
  integer (`ordered_probe_finishes` in
  [`entry/Ordered_Probe.thy`](entry/Ordered_Probe.thy)).

`solve_total m` (in `Entry.thy`) is O(m log m) for preparing the graph, plus
`37 · 288725124540000 · almost_linear (3(m + 1))`, plus smaller terms. Here
`almost_linear V = V (⌊log V⌋ + 2)²`. The constant contains a factor 127,
the most scaling rounds the input limits allow (see below). Counting the
rounds instead, the cost is O(m log² m · log(mW)), where W is the largest
absolute value of a negative weight, plus O(n) for the dense answer. This
bound holds for 64-bit inputs: the proof of the shell count uses L ≤ 64.

## How the proof works

The solver works in four steps. The proof first writes each step as a plain
HOL function in `math/` and proves it correct and fast there. It then writes
the step again as an imperative program and refines it to LLVM. That theorem
says the program returns what the HOL function returns, within a stated number
of credits.

1. **Check the input labels.** When n ≤ m + 1, both entries run up to three
   Bellman–Ford passes over the original edges in alternating order.
   A pass with no changes certifies the labels. Each finite label is the
   weight of a walk from the source, and every edge satisfies the distance
   inequality. The sparse entry packs the reachable labels in ascending
   vertex order. If the input is ineligible, all three passes change a
   label, or an addition leaves the signed 64-bit range, the full solver
   runs. [Input probe](math/Dense_Probe.thy) · [Sparse output](entry/Sparse_Probe_Output.thy)
2. **Keep the reachable part.** A depth-first search numbers the k reachable
   vertices from 0 to k − 1. Keeping the cheapest arc between each pair
   preserves distances and reachable negative cycles, including self-loops.
   A scan in depth-first order settles every graph whose reachable cycles
   contain only nonnegative edges. [DFS](math/DFS_Model.thy) · [Compaction](math/Reachable_Compaction.thy) · [Parallel edges](math/Input_Graph.thy) · [Ordered scan](math/Scan_Model.thy)
3. **Scale.** Each scaling round either finds a negative cycle or computes
   prices that make every edge cost of that round nonnegative. A recursion
   computes the prices: it splits the graph into pieces with ball searches,
   solves the pieces, and merges their answers.
   ([scaling](math/Scaling_Model.thy), [split](math/Split_Model.thy),
   [merge](math/Merge_Model.thy), [recursion](math/Potential_Model.thy))
4. **Recover the distances.** With the final prices every edge cost is
   nonnegative, so Dijkstra's algorithm finds shortest paths. Removing the
   prices leaves each path's weight times a scale factor, plus 2 per edge. A
   shortest simple path has fewer than k edges and the factor is above 2k, so
   rounding down after dividing by the factor gives the exact distance, even a
   negative one. A checked conversion to int64 reports overflow.
   ([Dijkstra](math/Dijkstra_Model.thy), [compact solver](math/Compact_Solver.thy),
   [sparse answer](math/Sparse_Solver.thy))

The cost bound has four parts. Sorting the edges and the depth-first search
cost O(m log m) ([DFS work](math/DFS_Work.thy)). A split charges each ball
search to the core it finally accepts. Its budgets add up to a constant times
that core, and the accepted cores of one side do not overlap, so a split of a
piece of size x costs O(x log x) ([ball budgets](math/Ball_Budget.thy),
[center search](math/Center_Budget.thy), [whole split](math/Split_Budget.thy)).
A merge round costs time linear in the sizes of the piece and its children
([merge work](math/Merge_Closure_Work.thy)). Summed over the recursion, one
scale costs O(V log² V) for a compact graph of size V
([recursion](math/Recursion_Cost.thy)). There are bits(W) + bits(k) + 1
scales for k reachable vertices. With 64-bit weights and k < 2^62 that is at
most 127 (`scales_le` in [scaling](math/Scaling_Model.thy)), and
`scaling_work` in [the scaling loop](top/Scaling_Prog.thy) multiplies by this
127.

Both ball searches of a split use 384L shells, where L is the bit length of
the compact graph's size. For the light search, `lsearch_size_sensitive`
shows for every L that the ball reaches the heavy threshold after at most
25L · bits(L − 1) failed shells, and `lsearch_not_fail` compares this with
384L for L ≤ 64. This is what removes the nested logarithm from the cost of a
scale. ([light-shell proof](math/Shell_Model.thy))

## Adaptive splitting on a growing-word RAM

The short local split can exhaust its shells as the word size grows.
The C++ solver then discards the attempt and runs the staged constructor.
The two constructors may be mixed in one recursion. Appendix C of the
paper proves a deterministic O(V log²(2+V)) word-operation bound per
scale, including failed attempts. Isabelle proves the public all-staged algorithm on arbitrary integer
weights and graph sizes. `staged_public_correct` covers coalescing, signed
distances, unreachable vertices and reachable negative cycles.
`all_scale_bills` sums the computed stage charges on the correction inputs
actually visited. The C++ radix queue and mutable workspace still need
an instruction-level refinement to attach this bound to that binary.
[Paper](../paper/paper.pdf)

| Theories | What they prove |
|---|---|
| `adaptive/Adaptive_Driver`, `Adaptive_Frontier` | Both outcomes of the computed restart driver, including ambient searches, and the sizes, credits and potential of the actual recursive children. |
| `residue/Word_Scaling` | The scale loop with no bound on word size, its correction contract, and a cost bound from local bills for visited nodes. |
| `residue/Dyadic_Certificate`, `Residue_Scaling` | The largest accepted dyadic modulus, its scan count, negative-cycle preservation and exact signed distance recovery. |
| `residue/Adaptive_SSSP` | The computed modulus equals the common modulus of source-walk differences. The scaling reduction gives the original distance specification given a restricted-correction solver. The direct Dijkstra case requires no corrections. |
| `adaptive/Adaptive_Work` | The per-parent cost of a discarded local attempt can be added throughout the recursion within the quadratic-logarithmic budget. |
| `Shell_Limit` | A sequence of ball masses on which L(log₂ L − 3) shell tests fail. |
| `Reconstruction_Potential`, `Staged_Merge` | The decrease of the split potential pays for merges at several widths (`product_tree_budget`). |
| `Peeling`, `Peel_Padding`, `Stage_Radii`, `Peel_Cursor` | Peeling in stages with integer radii, and the cost of the generated shell cursor. |
| `Residual`, `Residual_Price`, `Budgeted_Divider`, `Center_Doubling`, `Fixed_Shells`, `Local_Division`, `Trace_Divider`, `Budgeted_Trials`, `Queue_Traces` | The residual cover and the budgets of its searches. |
| `Restart_Driver`, `Restart_Scans`, `Ambient_Heavy`, `Stage_Conservation` | The restart driver returns within 2^τ attempts, and both of its outcomes conserve the potential. |
| `Stage_Accounting`, `Reconstruction_Work`, `Completed_Work` | The total work of the searches, the center scans and the merge rounds (`computed_small_work`). |
| `Radix_Search`, `Radix_Encoding`, `Radix_Work`, `Queue_Work`, `Ball_Queue` | A monotone radix queue for the ball searches and its amortized cost. |
| `Staged_LLVM` | The generated merge applied to a padded cover (`padded_region_into_correct`). |
| `Ordered_Cuts` | The cuts that one scan finds in a fixed vertex order (`scan_padded`). |

## Executable residue solver

Isabelle generates a complete Standard ML solver for the local constructor.
Its public entry checks vertex IDs, signed 64-bit input weights and the edge
count. It computes the endpoint modulus and every required correction, then
returns distances, a reachable negative cycle, or signed output overflow.
The public theorem covers every accepted edge list. The final heap on compact
rows also has a separate correctness theorem over arbitrary integer weights.
[Public proof](residue/Residue_Public.thy) · [Code generation](residue/Residue_Code.thy)

From the repository root, regenerate the module and run the standalone
Bellman–Ford comparison with a Standard ML implementation such as Poly/ML.

```sh
proof/build.sh Mikan_Residue
poly --script tests/residue_sml.ML
```

The public entry is `Residue_SSSP.residue_sssp` in the generated module.
Use `nat_of_integer` for nonnegative vertex IDs and `Int_of_integer` for
weights. The signed-distance results can be read with `integer_of_int`.
This export uses ML lists. The instruction bounds for the LLVM program use
array representations. [Generated Standard ML](generated/residue_sssp.ML)

The staged variant accepts arbitrary integer weights and returns exact signed
distances. From the repository root, build and check it with

```sh
proof/build.sh Mikan_Adaptive
poly --script tests/staged_sml.ML
```

`Staged_SSSP.staged_public` uses the same integer conversions. Its public
correctness theorem covers every valid finite edge list. The signed 64-bit
local export also checks the overflow status. [Generated staged Standard ML](generated/staged_sssp.ML)

The band solver of Theorem 1.2 has the same interface,
`Band_SSSP.band_public`, and the same correctness statement,
`band_public_correct`. Its constructor runs the block test, keeps the cores
and bands of the accepted cuts and executes the inner and outer merges. Its
searches run under doubling budgets in both directions, and
[`band/Band_Budget`](band/Band_Budget.thy) bounds what they spend: at most
`12(1+G)` times the pad per accepted cut, and `(26(1+G)+8)` times the piece
per constructor. [`band/Band_Bill`](band/Band_Bill.thy) adds the merges, which cost
their round limit plus one times the mass of their pieces, charges searches
`√L+1` per settled unit (radix queue and trace read), and adds the trials.
Over the calls of one correction, recorded by an evaluation proven to return
the solver's answer (`band_traced_answer`), the total is at most
`3·2^25·V·L²/b` (`band_trace_scale_bill`). [`band/Band_Cost`](band/Band_Cost.thy) sums it over the
corrections that scaling visits (`band_all_scale_bills`), as `all_scale_bills`
does for the staged solver. [`band/Band_Cursor`](band/Band_Cursor.thy) reads a
trace for the block test with the staged solver's verified shell cursor: each
pass makes at most `q+1` tests and spends at most `20q+14` LLVM credits on `q`
records.

```sh
proof/build.sh Mikan_Band
poly --script tests/band_sml.ML
```

The session `Mikan_RAM` checks the costs behind these charges on a unit-cost
RAM. Its programs live in the `tick` monad of [`ram/Tick`](ram/Tick.thy),
which pairs a value with a step count and with the largest number that any
step wrote: an array read or write is one step, and a pass over a list costs
its length. Each
program returns exactly the value of the HOL function it implements. They
cover the radix queue, the band searches, trials and constructor, both merges,
the scaling loop, the depth-first search, the compaction, the certificate scan,
the final Dijkstra search and the two tables that the searches read.
[`ram/Public_RAM`](ram/Public_RAM.thy) composes them into `rpublic`, which
starts from the raw edge list. `rpublic_correct` states that it meets the
contract of `band_public_correct` within `public_bound n m W` steps, and
`public_bound_explicit` puts that bound in the form
O(n + m + (min(m,n²)+1) log²n log(nW) / log log n).
[`ram/Public_Rate`](ram/Public_Rate.thy) compares it with Duong's
O((m + n log log n) log²n log(nW)): `public_below_duong` bounds it, times
log₂log₂n, by 2⁶⁶ times Duong's expression for n ≥ 16, and
`public_little_o_duong` makes it at most ε times that expression for all
large n, uniformly in m and W. The `_Mag` theories
bound the numbers. [`ram/Public_Mag`](ram/Public_Mag.thy) proves
`rpublic_mag`: every value that a step of `rpublic` writes is at most
2⁶² (n + m + U + 2)⁴, where U is the largest vertex number or absolute weight
in the input. Words of O(log(n + m + U)) bits therefore hold every stored
value, and `rpublic_word_ram` states the contract, the step bound and this
word bound together. [`ram/Flat_Steps`](ram/Flat_Steps.thy) checks every
program that `rpublic` reaches: each step is an expression of constant size
over word operations, charged at least its work, so its intermediate values
fit in a constant number of words; and each list can be one array changed in
place, since no list is read after a step changed it and no shared list is
changed. The two checks are Standard ML programs
([`ram/Flat_Audit.ML`](ram/Flat_Audit.ML), [`ram/Own_Audit.ML`](ram/Own_Audit.ML))
that read the programs' equations; [`ram/Audit`](ram/Audit.thy) tests them
on programs that break their rules.

```sh
proof/build.sh Mikan_RAM
```

[Generated band Standard ML](generated/band_sssp.ML)

The optional native `mikan_checked` library passes IDs from the adaptive C++
solver to `mikan_hint_fill` and then to the sparse or dense generated entry.
For every sequence of unsigned IDs the resulting walks and distances are
exactly those of the original graph. The composed triples account for the
gather, both function calls, the native entry and its output store. A parent-before-child order of
tight tree edges gives a linear sparse check when all outgoing candidate sums
fit. The standalone C++ computation of the proposal has a separate cost.
[Edge-order and cost proof](residue_llvm/Proposed_Order.thy) · [Native composition](entry/Hinted_Entry.thy)

## Where to find things

| Directory | Session | What it holds |
|---|---|---|
| `spec/` | `Mikan_Spec` | The contract, in plain HOL. |
| `math/` | `Mikan_Math` | The algorithm as HOL functions, with its correctness and cost proofs. |
| `shared/` | `Mikan_Shared` | Counted loops, refinement methods, heap operations, Dijkstra in NREST and the cursor cost. |
| `thys/` | `Mikan_Verified` | Fixed-width LLVM implementations of the ordered scan, edge index, DFS, Dijkstra, ball search, merge and dense probe. |
| `solver/` | `Mikan_Solver` | The split and the recursive potential in LLVM, and the application of the merge to a staged cover in `Staged_LLVM`. |
| `top/` | `Mikan_Top` | The scaling loop, the solver on the compact graph with its total cost (`mikan_solve_credits`), and the dense output. |
| `entry/` | `Mikan_Entry_Checks` | Input validation, the sparse and dense entry theorems, and replay of a proposed edge order. |
| `entry/export/` | `Mikan_Entry` | LLVM generation from the checked entries. |
| `residue/` | `Mikan_Residue` | Streamed certificates, shortened local corrections, signed heap recovery and the public Standard ML export. |
| `residue_llvm/` | `Mikan_Residue_LLVM` | The final heap, signed recovery, and proposed edge orders. |
| `adaptive/` | `Mikan_Adaptive` | The computed staged plan, recursive budgets and adaptive accounting. |
| `band/` | `Mikan_Band` | The wide-block search, its matching mass-profile obstruction, the band-cover merge, the tree bound from local incidence charges, the budgets of the band searches, the bill of one correction, and the executable band solver with its public correctness theorem. Sections 6 and 7 of the [paper](../paper/paper.pdf) give the full word-RAM argument for this algorithm, Mikan. |
| `deep/` | `Mikan_Deep` | Sections 8 and 9 give the deep split of Theorem 1.3. Section 12 explains the proofs of the computed corrections on CSR rows, the band fallback, public correctness and the total correction charge. |
| `batch/` | `Mikan_Batch` | Public HOL correctness and charges over all visited scales for Section 10. |
| `batch_grids/`, `batch_capped/`, `batch_thin/` | `Mikan_Batch_Grids` through `Mikan_Batch_Thin` | Separate grid parameters, capped local searches and heavy cuts. |
| `batch_plan/`, `batch_charge/`, `batch_retry/`, `batch_shape/` | `Mikan_Batch_Plan` through `Mikan_Batch_Shape` | Division, retries and merge charges for Section 11. |
| `batch_gridwords/` | `Mikan_Batch_Gridwords` | Word computations of the grid parameters and cutoff. |
| `batch_veb/` through `batch_vball/` | `Mikan_Batch_Veb` through `Mikan_Batch_Vball` | Integer set, reusable multiset queue and timed ball search. |
| `batch_signed/`, `batch_total/` | `Mikan_Batch_Signed`, `Mikan_Batch_Total` | Public HOL correctness and total correction charges for Section 11. |
| `batch_ram/` | `Mikan_Batch_RAM` | Batched charges in the original input size and counted seeded searches. |
| `batch_local/` | `Mikan_Batch_Local` | Local splits with the peel width of the residual merge. |
| `batch_llvm/` | `Mikan_Batch_LLVM` | Timed setup, grid, block reader, paired seeded search and trace recovery. |
| `batch_division/` | `Mikan_Batch_Division` | Live intersections, target visits, mask updates and cut storage. |
| `batch_pass/` | `Mikan_Batch_Pass` | Table construction, tolerance rule, conditional removal loop and heavy ending. |
| `batch_layout/` | `Mikan_Batch_Layout` | Pairing, cleanup and timed transition from a completed division. |
| `batch_driver/` | `Mikan_Batch_Driver` | Iteration and combined cost given a timed division routine. |
| `batch_wide/` | `Mikan_Batch_Wide` | Directional packing and the unique slot for the remainder. |
| `batch_splice/` | `Mikan_Batch_Splice` | Split a padded piece and clip local rows to its exact subset. |
| `batch_traverse/` | `Mikan_Batch_Traverse` | Traverse alternating children and separators. |
| `batch_walk/` | `Mikan_Batch_Walk` | Recursive division and its cost by level. |
| `batch_output/` | `Mikan_Batch_Output` | Trim and number the tables of a completed traversal. |
| `batch_build/` | `Mikan_Batch_Build` | Timed residual division and the full loop over remainders. |
| `batch_pair/` | `Mikan_Batch_Pair` | Construct both merge nodes and locate the inner solution. |
| `batch_credits/` | `Mikan_Batch_Credits` | Sum construction credits over the original input. |
| `batch_merge/` | `Mikan_Batch_Merge` | Execute one node with a timed child solver. |
| `batch_reuse/` | `Mikan_Batch_Reuse` | Pass the saved labels to one slot and release the unused array. |
| `batch_join/` | `Mikan_Batch_Join` | Execute both merge nodes. |
| `batch_accounting/` | `Mikan_Batch_Accounting` | Bound table sizes and merge overhead. |
| `batch_clock/` | `Mikan_Batch_Clock` | Allocate a recursive time budget and bound it at the root. |
| `batch_fallback/` | `Mikan_Batch_Fallback` | Test the mass cutoff and refine the band fallback. |
| `batch_test/` | `Mikan_Batch_Test` | Refine the trial passes and compute the capped diameter for a split. |
| `deep_ram/` | `Mikan_Deep_RAM` | Input-size charge bound, setup, region tests, decisions at restart centers, heavy endings, wide-cut scans and fallback proofs. |
| `deep_llvm/` | `Mikan_Deep_LLVM` | LLVM instruction credits for these operations and the public fallback case. |
| `ram/` | `Mikan_RAM` | Step-counted programs on a unit-cost RAM: the radix queue, the band solver, scaling, Dijkstra and the front end, composed into `rpublic` with its step bound and a bound on every value it stores. |
| `ram_llvm/` | `Mikan_Word_Ops` | LLVM refinements of the counted RAM operations, including the radix queue, heap, search and merge. |
| `ram_llvm/band/` | `Mikan_RAM_LLVM` | Recursive band solver, public input processing and scaling operations in LLVM. |
| `mikan_llvm/` | `Mikan_LLVM` | The public Mikan solver, its LLVM instruction bound, and the word-width proof for 64-bit inputs. |
| `staged/` | `Mikan_Staged` | Accounting and correctness components for the adaptive algorithm. |
| `generated/` | | Generated LLVM IR, C headers, and Standard ML solvers. |
| `graph_library/` | `Mikan_Graph_Library` | The contract compared with the Isabelle Graph Library, in a separate Isabelle2025-2 build. |

Only `generated/mikan_entry.ll` goes into the `mikan` library. The other LLVM
modules expose individual operations for the C++ tests.

## What you have to trust

1. [`spec/SSSP_Spec.thy`](spec/SSSP_Spec.thy), the contract. It imports only
   `Main`. The entry theorems also use `check_status` and the result encodings
   in `entry/Entry.thy`, so read those too.
   [`graph_library/Library_Agreement.thy`](graph_library/Library_Agreement.thy)
   shows that the contract's negative cycles, reachable vertices and distances
   are those of the [Isabelle Graph Library](https://github.com/mabdula/Isabelle-Graph-Library)'s
   Bellman–Ford, so you can also read the contract through that library's definitions.
2. Isabelle and its kernel.
3. Isabelle-LLVM's semantics of LLVM, its code generator and its cost model.
   [Entry_Export.ML](entry/export/Entry_Export.ML) schedules the preprocessing
   passes for the five functions named in [Library_Export](entry/export/Library_Export.thy).
4. Clang. The generator writes an x86-64 target triple and data layout, and
   Clang replaces them with the host's (`--target`).
5. `src/verified.cpp`. It passes `graph.edges()`, its length, the vertex count
   and the source to the generated code and copies the result arrays.
   `static_assert`s check its structs against the LLVM types.
6. The framework's `third_party/isabelle_llvm_time/src/lib_isabelle_llvm.c`,
   which allocates and frees memory. It aborts the process when an allocation
   fails.
7. The RAM interpretations in `Mikan_RAM` and `Mikan_Deep_RAM` also rely on
   `ram/Flat_Audit.ML` and `ram/Own_Audit.ML`. These are ML checks on
   the counted programs, outside the logic of Isabelle/HOL.

The hand-written C++ solver, `mikan::reference` (the `mikan_reference` target),
is not verified. It is the readable version of the algorithm and the baseline
in tests and benchmarks. A Clang build of `mikan` does not contain it.

## Build

The proofs need [Nix](https://nixos.org/download/) and git. The LLVM export
also needs Clang. Nix supplies Isabelle2026 on x86-64 and arm64 Linux and on
Apple silicon Macs.

```sh
proof/setup.sh     # pinned Isabelle2026, AFP and Isabelle-LLVM with Time
proof/build.sh     # check all sessions in proof/ROOT and refresh generated/
proof/isabelle.sh jedit   # interactive, with the same settings
```

For quick feedback on the contract, run `proof/build.sh Mikan_Spec`.
`proof/build.sh Mikan_Math` also checks the dense and sparse solvers without
building the LLVM refinements.

For separate widths, run `proof/build.sh Mikan_Batch_Total`. For
the common width, run `proof/build.sh Mikan_Batch` for the
solver and charges, `proof/build.sh Mikan_Batch_RAM` for the counted
operations and `proof/build.sh Mikan_Batch_Test` for the instruction proofs
and recursive budget.

To work on the deep algorithm, select `Mikan_Deep` and its dependencies.
The following command gives one session up to seven worker threads.

```sh
time env MIKAN_ISABELLE_THREADS=7 proof/build.sh Mikan_Deep
```

For the counted setup, center decisions, saved-center passes, residual
extraction, restart search and fallback, use `proof/build.sh Mikan_Deep_RAM`.
For their instruction proofs, use `proof/build.sh Mikan_Deep_LLVM`.
The latter reuses the `Mikan_LLVM` heap and imports the deep theories
it needs. Edits confined to the deep theories leave the compiled band
machine and fixed-width library available for reuse.

The deep theories use `Mikan_Band` for the fallback. The cursor analysis
uses the cost of advancing through sorted points from
[`Shell_Points`](shared/Shell_Points.thy). The array implementation in
[`Shell_Cursor`](thys/Shell_Cursor.thy) uses that same cost in the separate
`Mikan_Verified` branch. A full `proof/build.sh` checks both branches.

For the LLVM proof of the band solver, `Mikan_Word_Ops` checks the operations
on words and arrays. Both Dijkstra and the radix queue use the heap bounds.
They can be checked in parallel. [Bucket_W](ram_llvm/Bucket_W.thy)
provides the common array operations for the split and merge. This lets
the merge and execution proofs proceed independently of center collection
and the layout of the split. In [Trial_W](ram_llvm/Trial_W.thy), Sepref
checks the arithmetic for the grid before it considers the search arrays.
In [Collect_W](ram_llvm/Collect_W.thy), it checks the transfer or release
of a record array separately from the loop over centers. The simulation
proofs still account for the cost of the complete loops.

In each Dijkstra implementation, Sepref
first refines the scan of one adjacency list. The outer loop uses this
result for each settled vertex. For variable word sizes, the caller proves
that the signed literal 2 fits before the first scan. The recursive band
proof in `Mikan_RAM_LLVM` reuses the compiled `Mikan_Word_Ops` session.
[Public_W](ram_llvm/band/Public_W.thy) checks input preparation and the
first part of scaling independently of [Band_W](ram_llvm/band/Band_W.thy).
The final public refinement imports both. The oracle checks in these
theories collect the stated theorems and inspect their dependencies once
at the end of each theory.

Run `proof/build.sh Mikan_Entry_Checks` to check the entry contracts.
The target `Mikan_Entry` also exports the library from that session's
heap. [Library_Export](entry/export/Library_Export.thy) starts
normalizing the large internal procedures at the same time as the public
entries. Extraction of recursive definitions is sequential because it
changes the theory. Isabelle can then normalize and format the resulting
equations in parallel. The exporter follows calls until it has equations
for every callee. It checks for open premises and oracle dependencies
before passing the equations to Isabelle-LLVM's parser and backend.

Set `MIKAN_ISABELLE_JOBS` and `MIKAN_ISABELLE_THREADS` to control parallel
sessions and threads per session. The defaults are two and four.

For a comparable timing, run `time proof/build.sh` and record which
sessions have a `Building` line. Isabelle reuses unchanged session heaps.
Editing a deep theory can recheck all three deep sessions while reusing
the band solver and the fixed-width library. Editing a shared RAM
operation also invalidates its LLVM clients. A first installation has
the additional cost of building the framework and AFP dependencies.

To recheck all three deep sessions from source without editing any files,
run the following command after the dependencies are built.

```sh
time proof/build.sh -c Mikan_Deep Mikan_Deep_RAM Mikan_Deep_LLVM
```

The `-c` flag clears the selected session caches and any sessions that
depend on them. Look for a `Cleaned` and a `Finished` line for each of the
three sessions. This measures the time to recheck the deep solver and its
current implementation proofs with the shared results already available.
Use the default `proof/build.sh` to check all sessions in `proof/ROOT`.

To limit a solver build to five minutes, including startup and heap saving,
use the system `timeout` command through `MIKAN_BUILD_TIMEOUT`.

```sh
proof/build.sh Mikan_Verified Mikan_Staged
time env MIKAN_BUILD_TIMEOUT=300s proof/build.sh Mikan_Solver
```

The first command prepares the dependencies. The optional time limit covers
the entire second invocation, including any dependencies that need rebuilding.
Check that the log says `Building Mikan_Solver`. To repeat the measurement
without editing a theory, pass `-c Mikan_Solver` to the second command. This
clears the cached solver and its downstream sessions `Mikan_Top`,
`Mikan_Entry_Checks` and `Mikan_Entry`, keeping the dependencies cached.

[`sepref_solver`](shared/Solver_Refinement.thy) checks common 64-bit literals
once and tracks the components of unpacked pairs. At each branch join,
Sepref works out which arrays to free using only the two branches' resources.
For the split and recursive potential, [`sepref_nested`](solver/Nested_Refinement.thy)
also proves nested expressions separately. Isabelle checks the resulting theorem
against the original goal and returns any outstanding constraints to Sepref.
These rules are local to the two methods.

The toolchain and compiled heaps go into the gitignored `tools/`. The first
build also builds the framework and its AFP dependencies, so it takes much
longer than later ones.

The Graph Library needs Isabelle2025-2, so the comparison with it has its own
build, which reads the same `spec/SSSP_Spec.thy`. Its first run fetches
Isabelle2025-2, the AFP for it and the library through Nix:

```sh
proof/graph_library/build.sh
```

[`flake.nix`](../flake.nix) pins Isabelle2026 and AFP 2026, and for the Graph
Library comparison Isabelle2025-2, AFP 2025-2 and the library. Isabelle-LLVM
with Time comes from the `2026` branch of
[oToToT/isabelle_llvm_time](https://github.com/oToToT/isabelle_llvm_time),
pinned as the submodule `third_party/isabelle_llvm_time`. The Isabelle package,
[`isabelle.nix`](isabelle.nix), is the release archive with its theories
unchanged. It leaves out the VSCodium editor and changes only settings:
Isabelle's user files go into visible folders under `tools/home`, and
temporary files, including Java's, into `tools/tmp`. On Linux, the bundled
programs load their libraries from the Nix store, so they also run on NixOS.
The standalone export uses `process_theories` to load `Mikan_Export`.

C++ builds compile the IR committed in `generated/`, so they don't need
Isabelle. With `-DMIKAN_VERIFIED=OFF`, the library runs the hand-written C++
solver instead.
