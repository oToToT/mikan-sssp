/* Single-source shortest paths with negative weights, from the verified solver.
 *
 * mikan_solve runs the LLVM program that Isabelle exports at 256-bit words
 * (native/generated/mikan_witness.ll). The theorem mikan_library in
 * proof/main/Mikan_Theorems.thy states its answer and its instruction count for
 * every input of the class input32:
 *
 *     n + m + source + 8 + max over the arcs of max(tail, head, |weight|) < 2^32.
 *
 * Inside the class every shortest distance lies strictly between -2^62 and 2^62
 * (input32_distance in proof/main/Distance_Range.thy), so 64-bit results lose
 * nothing. This header, mikan_lib.c and mikan_abi.ll are unverified glue: they
 * check the class, widen the arcs to 256 bits and narrow the answer, checking
 * every narrowing. An allocation failure inside the solver aborts the process
 * (native/mikan_runtime.c).
 *
 * The solver recurses. Compiled at -O2 it may need about 2.3 MB of stack on the
 * deepest inputs of the class (native/README.md, a paper estimate that the proof
 * does not cover). Call it on a thread with at least 4 MB of stack.
 */
#ifndef MIKAN_H
#define MIKAN_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

struct mikan_arc {
    uint64_t tail;
    uint64_t head;
    int64_t weight;
};

enum mikan_status {
    /* reach and distance hold the answer. */
    MIKAN_DISTANCES = 0,
    /* cycle holds a negative cycle reachable from the source, of minimum mean
       among the reachable cycles. */
    MIKAN_NEGATIVE_CYCLE = 1,
    /* The source or an endpoint is not below n, out is null, or arcs is null
       while m > 0. */
    MIKAN_INVALID = 2,
    /* The input is outside the class input32; the solver did not run. */
    MIKAN_TOO_LARGE = 3,
    /* The glue could not allocate memory. A failed allocation inside the
       solver aborts instead. */
    MIKAN_NO_MEMORY = 4,
    /* The solver returned an answer that breaks the theorem. Never expected. */
    MIKAN_INTERNAL = 5
};

struct mikan_result {
    /* n flags: reach[v] is 1 when v is reachable from the source. */
    uint8_t *reach;
    /* n values: the shortest distance to v where reach[v], else 0. */
    int64_t *distance;
    /* The arcs of the cycle in order; each is an arc of the input. */
    uint64_t cycle_length;
    struct mikan_arc *cycle;
};

/* Fills *out on MIKAN_DISTANCES and MIKAN_NEGATIVE_CYCLE and clears it otherwise
   (unless out is null). Release it with mikan_result_free. */
enum mikan_status mikan_solve(uint64_t n, uint64_t m, uint64_t source,
                              const struct mikan_arc *arcs, struct mikan_result *out);

void mikan_result_free(struct mikan_result *result);

#ifdef __cplusplus
}
#endif

#endif
