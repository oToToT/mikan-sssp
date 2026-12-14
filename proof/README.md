# The Isabelle proof

Isabelle2026 checks Mikan from a 77-line contract for shortest paths down
to a program on a word RAM whose steps are all counted. Section 9 of the
[paper](../paper/paper.pdf) describes the proof. The explanations of the
individual arguments are in the theories.

## The two theorems

[Mikan_Theorems](main/Mikan_Theorems.thy) states both. Write

$$R = 1+n+m+\min(m,n^2)\,\frac{\log^{3/2}n\,\log(nW)}{\sqrt{\log\log n}}$$

where $n$ counts vertices, $m$ counts input arcs and $W$ is the maximum of
one and the magnitudes of the negative weights. Logarithms are base two
and clamped below by one.

* `mikan_word_ram` runs the solver on a RAM with one array of words.
  The registers hold $n$, $m$ and the source. Edge $i$ occupies cells
  $3i$, $3i+1$ and $3i+2$ of otherwise arbitrary memory. The run
  succeeds, preserves the input and writes its answer to consecutive
  words. The number of steps is at most $2^{18}(2+n+m+2^{95}\cdot 823294\cdot R)$.
  It counts evaluation, control, memory accesses, reading the input and
  writing the output.
* `mikan_llvm` runs the Isabelle-LLVM program `wcycle_entry_impl` on the
  edge list in one block of LLVM memory. It charges at most
  $2^{95}\cdot 823294\cdot R$ instructions. The
  [native driver](../native/README.md) exports this program.

The answer rejects exactly the malformed inputs. On a valid input it
consists of the distances with a mark on each reachable vertex, or of a
reachable negative cycle. The cycle is a simple cycle of input triples
of minimum mean among all reachable closed walks.

Both theorems state the answer twice.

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

Both need a sufficient word length, `witness_width b n A s`. With
absolute weights at most $Y$ it is at most $C+9\log_2(n+m+Y+8)$ for a
constant $C$ (`witness_width_log`). The instance `input64_llvm` covers
all unsigned 64-bit counts and signed 64-bit weights at 1024 bits.

## Sessions

[ROOT](ROOT) lists one session per folder.

| Folders | Content |
|---|---|
| `spec`, `graph_library` | The contract and its agreement with the Graph Library |
| `math`, `scaling_model`, `band`, `grid_model` | The solver as functions on unbounded integers. `grid_public_correct` proves the answers and `grid_log_correction_charges` bounds the work of the recursion |
| `counted` | The same steps as programs that count operations |
| `word_ops`, `reader`, `ball_search`, `merge`, `layers`, `local`, `division`, `batch`, `call`, `correction`, `scaling`, `input`, `cycle` | Timed refinements in Isabelle-LLVM, from one search up to the public program. `witness_ram_llvm` and `witness_instruction_bound` are the results |
| `llvm_run` | A run started from an edge list (`witness_execution`) and the 1024-bit instance |
| `ram_state`, `word_ram` | The translation to one array of words (`machine_refines`), the count of steps (`costed_call_sim`) and the input and output in consecutive words (`packed_word_ram`) |
| `main` | The two theorems |

## What is trusted

A reader must trust Isabelle's kernel, read the contract and read the
two cost models: the semantics of
[Isabelle-LLVM with Time](third_party/isabelle_llvm_time), ported here to
Isabelle2026, and the steps of the RAM program in
[Costed_Eval](ram_state/Costed_Eval.thy) and
[Meter_Arrays](ram_state/Meter_Arrays.thy). The RAM count does not model
the stack of activation records. Printing LLVM text, native compilation,
the C runtime and the C++ solver are outside the proof.

The project theories contain no `sorry` and declare no axioms. The top
theories use `Thm_Deps.all_oracles` to reject proofs depending on oracles.

## Build

Run from the repository root with Git and Nix installed. The replay also
needs Python 3.8 or newer.

```sh
proof/setup.sh                        # pinned Isabelle2026, AFP, Graph Library and LLVM with Time
proof/build.sh                        # all sessions in ROOT
proof/build.sh Mikan_Main             # the two theorems and everything they need
proof/build.sh Mikan_Graph_Library    # the contract against the Graph Library, without LLVM
proof/replay.py                       # check every project theory from source in one session
```

The first build creates reusable heaps under `tools/home`. The defaults
are `MIKAN_ISABELLE_JOBS=2` and `MIKAN_ISABELLE_THREADS=4`.

[replay.py](replay.py) does not read the project heaps. It keeps the
session qualifiers and imports and caches one parent session with the
external libraries. It requires proof checking (`quick_and_dirty` and
`skip_proofs` are both false). The default is eight threads.

After `proof/build.sh Mikan_LLVM_Run`, `native/export.sh` and
`native/link_cli.sh` build the [native executable](../native/README.md).

## Earlier exports

The C++ library still links the checked-in [baseline exports](generated/)
of an earlier solver. Their proofs are in the history at `f269c2e9e990`.
