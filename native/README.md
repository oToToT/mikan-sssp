# The verified native library

[`generated/mikan_witness.ll`](generated/mikan_witness.ll) is the LLVM text
of [`wcycle_entry_impl`](../proof/cycle/Cycle_Entry.thy) at 256-bit words,
exported by Isabelle. The theorem `mikan_library` in
[Mikan_Theorems](../proof/main/Mikan_Theorems.thy) states its answer and
its instruction count for every input with

$$n + m + s + 8 + Y < 2^{32},$$

where $Y$ is the largest endpoint or absolute weight. Inside this class every
shortest distance lies strictly between $-2^{62}$ and $2^{62}$
(`input32_distance`, also a conclusion of `mikan_library`). The program
first runs a FIFO label-correcting scan with a budget of $4m$ edge
examinations. When its queue empties, its labels are the answer
(`scan_certificate`); otherwise the full search runs.

[`mikan.h`](mikan.h) is the C interface:

```c
struct mikan_arc arcs[] = {{0, 1, 3}, {1, 2, -4}};
struct mikan_result r;
if (mikan_solve(3, 2, 0, arcs, &r) == MIKAN_DISTANCES)
    printf("%lld\n", (long long)r.distance[2]);   /* -1 */
mikan_result_free(&r);
```

`mikan_solve` returns `MIKAN_DISTANCES` with a reach flag and a 64-bit
distance per vertex, `MIKAN_NEGATIVE_CYCLE` with a simple cycle of input arcs
of minimum mean among the reachable cycles, `MIKAN_INVALID` when the source
or an endpoint is not below $n$ or a pointer argument is null, and
`MIKAN_TOO_LARGE` outside the class. `MIKAN_NO_MEMORY` means that the glue
could not allocate. If an allocation inside the solver fails, the
allocator aborts the process.
The library is the IR, the adapter [`mikan_abi.ll`](mikan_abi.ll), the glue
[`mikan_lib.c`](mikan_lib.c) and the allocator
[`mikan_runtime.c`](mikan_runtime.c). The CMake target `mikan_verified`
builds it, and `mikan::shortest_paths` in the C++ library calls it.

## Command line

`link_cli.sh` builds `tools/mikan-llvm/mikan_witness` from these files and
[`mikan_cli.c`](mikan_cli.c). It needs a 64-bit Clang with opaque pointers (tested with Clang 21).

```sh
native/link_cli.sh
python3 native/check_cli.py tools/mikan-llvm/mikan_witness --random 1024

printf '3 2 0\n0 1 3\n1 2 -4\n' | tools/mikan-llvm/mikan_witness
# 0 3 -1

printf '3 4 0\n0 1 1\n1 2 -2\n2 1 1\n2 2 -3\n' | tools/mikan-llvm/mikan_witness
# negative cycle 1
# 2 2 -3
```

The input is decimal `n m source` and then $m$ triples `tail head weight`,
separated by whitespace. Weights are signed 64-bit integers and the other
fields unsigned 64-bit integers. The output is `invalid`, one line of $n$
distances with `inf` for unreachable vertices, or `negative cycle k` and $k$
arcs. Malformed input exits with status 2 and an input outside the class
with status 4.

The [differential tests](check_cli.py) compare the decision and distances
with Bellman–Ford on arbitrary-precision integers and check every reported
cycle: its arcs, closure, simplicity, reachability and negative total. For
a cycle of length $k$ and weight $z$ they run Bellman–Ford again with weights
$k w(e)-z$. A reachable negative cycle there would have a smaller mean.

## Regenerating the IR

```sh
proof/setup.sh
proof/build.sh Mikan_LLVM_Run
native/export.sh
```

The [exporter](Mikan_Export.thy) runs the separate `Mikan_Native` session.
Isabelle-LLVM prints typed pointers. `export.sh` therefore passes the text
through LLVM's parser and verifier (`opt -passes=verify`, pinned in the
flake), which prints the same module with opaque pointers, and writes
`generated/mikan_witness.ll`. The output is deterministic.
`check_abi.py` checks its entry signature against the adapter.

## Scope

The theorem is about the timed shallow LLVM semantics. The exporter
requires oracle-free code equations. It opens the higher-order definitions
and uses the underlying unconditional definitions for local Sepref helpers.
In the [printing step](Mikan_Export.ML), repeated product types become named
LLVM structs and first-order helpers are shared as functions. The exporter
checks that implicit calls form an acyclic graph, so they could be inlined.
Only explicit calls are charged as calls in the proof.

A native allocation must pass a truncate-and-extend comparison before the
64-bit allocator sees its count; a count that does not fit executes
`llvm.trap`. The
[allocation lemmas](../proof/llvm_run/Mikan_Alloc_Width.thy) prove the
arithmetic and four extra instruction charges of this guard. On inputs of
the class every count fits. The C runtime
also checks the byte count and aborts when memory runs out. The export
transformations, the compiler, the linker, the allocator, the adapter, the
glue and the host's memory and stack limits are outside the proof.

The LLVM semantics has no call stack, so the proof says nothing about stack
space. Compiled at `-O2`, as by CMake and `link_cli.sh`, one level of the
recursion of the correction takes about 11 KB of stack on arm64 and x86-64. The
other calls, including the recursion of a division, add less than 0.1 MB.
The paper's progress rule (each child has at most $7/8$ of the mass or half
the parameter of its parent) allows at most about 210 levels on inputs of
the class. The program may therefore need about 2.3 MB of stack. This
bound is a paper argument, not a theorem. At `-O0` a level takes 58 to 89
KB, and deep inputs can overflow an 8 MB stack. Call `mikan_solve` on a
thread with at least 4 MB of stack; macOS gives secondary threads 512 KB.
