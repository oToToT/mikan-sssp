# Running the timed witness program

This is an optional native build of the current aligned solver. It
exports the 1024-bit instance of
[`wcycle_entry_impl`](../proof/cycle_entry/Cycle_Entry.thy). The CMake
library continues to use its checked-in baseline.

Run these commands at the repository root. The proof setup needs Git
and Nix. The command-line adapter needs Python 3 and a 64-bit Clang
with support for opaque LLVM pointers and C integers of 128 bits.

```sh
proof/setup.sh
proof/build.sh Mikan_Witness_ABI
native/export.sh
native/link_cli.sh
python3 native/check_cli.py tools/mikan-llvm/mikan_witness --random 1024
```

The exporter always runs the separate `Mikan_Native` session, reusing
the checked dependencies. Its default destination is
`tools/mikan-llvm/mikan_witness.ll`. Optional arguments are
`native/export.sh [output.ll]` and `native/link_cli.sh [solver.ll] [executable]`.
Set `CLANG` to choose the compiler. Rebuild the executable after changes
to the theories. No generated file is needed in version control.

## Single-graph format

Supply decimal `n m source` and exactly $m$ triples `tail head weight`,
separated by whitespace. Vertices are numbered from zero. Weights are
signed 64-bit integers. All other fields are unsigned 64-bit integers.
Tokens may be at most 127 bytes. A malformed stream is an I/O error.

```sh
printf '3 2 0\n0 1 3\n1 2 -4\n' | tools/mikan-llvm/mikan_witness
# 0 3 -1

printf '3 4 0\n0 1 1\n1 2 -2\n2 1 1\n2 2 -3\n' | tools/mikan-llvm/mikan_witness
# negative cycle 1
# 2 2 -3
```

| Output | Meaning |
|---|---|
| `invalid` | An endpoint or the source lies outside the graph. |
| One line of $n$ entries | Exact decimal distances in vertex order and `inf` for unreachable vertices. |
| `negative cycle k`, followed by $k$ triples | A simple cycle of original arcs, in traversal order, of minimum mean among reachable nonempty closed walks. |

Parallel arcs with identical triples are indistinguishable. No particular
starting vertex or tie-breaking order is promised. The
[differential tests](check_cli.py) first compare the decision and distances
with Bellman–Ford on arbitrary-precision integers. They check every
reported edge, closure, simplicity, reachability and negative total. For
a cycle of length $k$ and weight $z$, the tests run Bellman–Ford again
with weights $k w(e)-z$. A reachable negative cycle in that graph would
have strictly smaller mean.

## Scope

The Isabelle theorem [`input64_llvm`](../proof/witness_abi/Witness_ABI.thy)
is about the timed shallow LLVM semantics. Its program takes the array
length as a represented argument. The corollary
[`input64_execution`](../proof/execution/Witness_Run.thy) starts the same
program with the encoded input in one block, or a null pointer and empty
memory for an empty list, and bounds the charges of that execution.
The [RAM execution theorem](../proof/word_ram/Machine_Run.thy) concerns
a separate translation that uses word indices in one memory. The native
build exports the LLVM program. The wrapper checks its signature
before linking, preserves signed weights, prints full-width distances
and releases the three result arrays.

The [exporter](Mikan_Export.thy) requires oracle-free code equations.
It opens the higher-order definitions and uses the underlying unconditional
definitions for local Sepref helpers. In the [printing step](Mikan_Export.ML),
repeated internal product types become named LLVM structs. First-order
helpers are shared as functions. The exporter checks that implicit calls
form an acyclic graph, so they could be inlined. Only explicit calls are
charged as calls in the proof.

A native allocation must pass a truncate-and-extend comparison before
the 64-bit allocator sees its count. The [allocation lemmas](../proof/witness_abi/Mikan_Alloc_Width.thy)
prove the arithmetic and four extra instruction charges of this guard
when the count fits. The C runtime also checks the byte count. The export
transformations, compiler, linking, host memory and stack limits, allocator
and adapter are outside the formal proof. A native run can abort when
resources are insufficient. The wide words favor a direct test of the
proved instance over execution speed.
