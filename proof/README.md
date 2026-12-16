# The Isabelle proof

Isabelle2026 checks Mikan from a 67-line contract for shortest paths down
to a program on a word RAM whose steps are all counted. Section 9 of the
[paper](../paper/paper.pdf) describes the proof. The explanations of the
individual arguments are in the theories.

## The theorems

[Mikan_Theorems](main/Mikan_Theorems.thy) states them. Write

$$R = 1+n+m+\min(m,n^2)\,\frac{\log^{3/2}n\,\log(nW)}{\sqrt{\log\log n}}$$

where $n$ counts vertices, $m$ counts input arcs and $W$ is the maximum of
one and the magnitudes of the negative weights. Logarithms are base two
and clamped below by one.

* `mikan_word_ram` runs the solver on a RAM with one array of words.
  The registers hold $n$, $m$ and the source. Edge $i$ occupies cells
  $3i$, $3i+1$ and $3i+2$ of otherwise arbitrary memory. The run
  succeeds and writes its answer to consecutive words. It expands the
  triples in place into rows, overwriting the cells they came from,
  and at the end the rows still hold the input edges. The number of
  steps is at most $2^{18}(2+n+m+2^{95}\cdot 823294\cdot R)$.
  It counts evaluation, control, memory accesses, reading the input and
  writing the output.
* `mikan_llvm` runs the Isabelle-LLVM program `wcycle_entry_impl` on the
  edge list in one block of LLVM memory. It charges at most
  $2^{95}\cdot 823294\cdot R$ instructions.
* `mikan_library` is `mikan_llvm` at 256-bit words for every input with
  $n+m+s+8+Y<2^{32}$, where $Y$ is the largest endpoint or absolute
  weight. Every distance it returns lies strictly between $-2^{62}$ and
  $2^{62}$ (`input32_distance` in [Distance_Range](main/Distance_Range.thy)).
  The [native library](../native/README.md) exports this instance.

The answer rejects exactly the malformed inputs. On a valid input it
consists of the distances with a mark on each reachable vertex, or of a
reachable negative cycle. The cycle is a simple cycle of input triples
of minimum mean among all reachable closed walks.

Each theorem states the answer twice.

* `witness_contract` uses the [contract](spec/SSSP_Spec.thy), which
  imports only Isabelle's basic library.
* `library_contract` uses the
  [Isabelle Graph Library](https://github.com/mabdula/Isabelle-Graph-Library).
  Distances and reachability are those of its Bellman–Ford algorithm,
  and a reported cycle is a closed vertex list of negative weight.
  [Library_Agreement](graph_library/Library_Agreement.thy) proves in
  `graph_answer_iff` that the contract and the library accept the same
  answers. That session needs only the contract and the library. The
  library has no notion of a minimum mean, so that part is stated by
  `minimum_cycle_mean` alone.

The first two need a sufficient word length, `witness_width b n A s`.
Here $b$ is the room per input word and per charge that the layout of
memory may use. `mikan_llvm` takes $b=0$; `mikan_word_ram` needs
$b\ge2^{18}$ (`step_rate`) for its addresses and step count, so its
words are longer. For every input the width is at most
$204+9\,\mathrm{bits}(n+m+Y+s+8)+\mathrm{bits}((b+1)\cdot823295)$
(`witness_width_poly`). On valid inputs it is at most
$240+\mathrm{bits}((b+1)\cdot823295)+9\log_2(n+m+W'+8)$, where $W'$
bounds the absolute weights (`witness_width_log`). `input32_width`
bounds the width at $b=0$ by 256 for the inputs of `mikan_library`:
there the numbers it must hold stay below $2^{255}$ (`input32_room`).

The public program first runs a FIFO label-correcting scan with a budget of
$4m$ edge examinations and returns its labels when the queue empties.
`scan_certificate` in [Queue_Certificate](cycle/Queue_Certificate.thy)
proves such labels correct, and `entry_checked` in
[Public_Entry](cycle/Public_Entry.thy) charges the scan to the same bound.

## Sessions

[ROOT](ROOT) lists one session per folder.

| Folders | Content |
|---|---|
| `spec`, `graph_library` | The contract and its agreement with the Graph Library |
| `math`, `scaling_model`, `band`, `grid_model` | The solver as functions on unbounded integers. `grid_public_correct` proves the answers and `grid_correction_bill` bounds the work of the recursion |
| `counted` | The same steps as programs that count operations |
| `word_ops`, `reader`, `ball_search`, `merge`, `layers`, `local`, `division`, `batch`, `call`, `correction`, `scaling`, `input`, `cycle` | Timed refinements in Isabelle-LLVM, from one search up to the public program. `witness_ram_llvm` and `witness_instruction_bound` are the results |
| `llvm_run` | A run started from an edge list (`witness_execution`) and the 256-bit instance (`input32_llvm`) |
| `ram_state`, `word_ram` | The translation to a counted program on one array of words (`word_program_refines`), its run on an edge list (`word_step_execution`) and the input and output in consecutive words (`packed_word_ram`) |
| `main` | The theorems and the range of the 256-bit distances (`input32_distance`) |
| `profiles` | Two mass profiles from the history of the design, outside the algorithm: shell tests that fail `L (log2 L - 3)` times in a row (`shell_mass_lower_bound`) and a staircase on which no peel is light (`band_window_obstruction`, `choose_band_exhausts`) |
| `witness` | A negative cycle from a failed call: tracing tight edges back from the labels of a failed pass (`trial_witness`) or merge (`combine_witness`) gives a path from the source and a simple cycle of negative weight (`source_negative_cycle`) |

## What is trusted

A reader must trust Isabelle's kernel, read the contract and read the
two cost models: the semantics of
[Isabelle-LLVM with Time](third_party/isabelle_llvm_time), ported here to
Isabelle2026, and the steps of the RAM program in
[Costed_Eval](ram_state/Costed_Eval.thy) and
[Meter_Arrays](ram_state/Meter_Arrays.thy). Like the LLVM semantics, the
RAM model has no stack of activation records: a call is one step, and
the values it passes and returns are not words of memory. Forming a
function value costs one step, whatever it captures. The program text
is fixed, so these costs are bounded by a constant of the program, but
the model does not count them. Printing LLVM text, native compilation,
the C runtime and the C++ solver are outside the proof.

The project theories contain no `sorry` and declare no axioms. The
export theory [Mikan_Export](../native/Mikan_Export.thy) reads the
defining equations of Sepref helpers with `Thm.axiom`. These are
definitions that the kernel already holds, not new axioms. The top
theories use `Thm_Deps.all_oracles` to reject proofs depending on oracles.

## Build

Run from the repository root with Git and Nix installed. The replay also
needs Python 3.8 or newer.

```sh
proof/setup.sh                        # pinned Isabelle2026, AFP, Graph Library and LLVM with Time
proof/build.sh                        # all sessions in ROOT
proof/build.sh Mikan_Main             # the theorems and everything they need
proof/build.sh Mikan_Graph_Library    # the contract against the Graph Library, without LLVM
proof/replay.py                       # check every project theory from source in one session
```

The first build creates reusable heaps under `tools/home`. The defaults
are `MIKAN_ISABELLE_JOBS=2` and `MIKAN_ISABELLE_THREADS=4`.

[replay.py](replay.py) does not read the project heaps. It keeps the
session qualifiers and imports and caches one parent session with the
external libraries. It also replays the export theory of the
[native library](../native/README.md) and writes its LLVM text to
`tools/mikan-replay`. It requires proof checking (`quick_and_dirty` and
`skip_proofs` are both false). The default is eight threads.

After `proof/build.sh Mikan_LLVM_Run`, `native/export.sh` regenerates the
LLVM text of the [native library](../native/README.md).
