/* Unverified glue around the verified solver; see mikan.h. */
#include "mikan.h"

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(struct mikan_arc) == 24, "the adapter reads three 64-bit fields");
_Static_assert(offsetof(struct mikan_arc, head) == 8, "unexpected head offset");
_Static_assert(offsetof(struct mikan_arc, weight) == 16, "unexpected weight offset");

extern int mikan_run(uint64_t n, uint64_t m, uint64_t source, const struct mikan_arc *arcs,
                     uint64_t *tag, void **marks, void **labels, uint64_t *length, void **cycle);
extern int mikan_get_mark(const void *marks, uint64_t i);
extern int mikan_get_label(const void *labels, uint64_t i, int64_t *dst);
extern int mikan_get_cycle_arc(const void *cycle, uint64_t i, struct mikan_arc *dst);
extern void mikan_free_result(void *marks, void *labels, void *cycle);

#define CLASS_LIMIT (UINT64_C(1) << 32)

static uint64_t magnitude(int64_t w) {
    return w < 0 ? (uint64_t)0 - (uint64_t)w : (uint64_t)w;
}

/* input32 of proof/llvm_run/Witness_ABI.thy. Every term is checked below 2^32
   before it is added, so the sum cannot wrap. */
static int in_class(uint64_t n, uint64_t m, uint64_t source, const struct mikan_arc *arcs) {
    if (n >= CLASS_LIMIT || m >= CLASS_LIMIT || source >= CLASS_LIMIT) return 0;
    uint64_t largest = 0;
    for (uint64_t i = 0; i < m; ++i) {
        uint64_t w = magnitude(arcs[i].weight);
        if (arcs[i].tail > largest) largest = arcs[i].tail;
        if (arcs[i].head > largest) largest = arcs[i].head;
        if (w > largest) largest = w;
        if (largest >= CLASS_LIMIT) return 0;
    }
    return n + m + source + 8 + largest < CLASS_LIMIT;
}

void mikan_result_free(struct mikan_result *result) {
    if (!result) return;
    free(result->reach);
    free(result->distance);
    free(result->cycle);
    memset(result, 0, sizeof *result);
}

enum mikan_status mikan_solve(uint64_t n, uint64_t m, uint64_t source,
                              const struct mikan_arc *arcs, struct mikan_result *out) {
    if (!out) return MIKAN_INVALID;
    memset(out, 0, sizeof *out);
    if (m > 0 && !arcs) return MIKAN_INVALID;
    if (!in_class(n, m, source, arcs)) return MIKAN_TOO_LARGE;
    uint64_t tag, length;
    void *marks, *labels, *cycle;
    int run = mikan_run(n, m, source, arcs, &tag, &marks, &labels, &length, &cycle);
    if (run == 2) return MIKAN_NO_MEMORY;
    if (run != 0) return MIKAN_INTERNAL;
    enum mikan_status status = MIKAN_INTERNAL;
    if (tag == 0 && length == 0) {
        status = MIKAN_INVALID;
    } else if (tag == 1 && length > 0 && cycle) {
        out->cycle = malloc((size_t)length * sizeof *out->cycle);
        out->cycle_length = length;
        status = out->cycle ? MIKAN_NEGATIVE_CYCLE : MIKAN_NO_MEMORY;
        for (uint64_t i = 0; status == MIKAN_NEGATIVE_CYCLE && i < length; ++i)
            if (!mikan_get_cycle_arc(cycle, i, &out->cycle[i])) status = MIKAN_INTERNAL;
    } else if (tag == 3 && length == 0 && marks && labels) {
        out->reach = calloc((size_t)n, 1);
        out->distance = calloc((size_t)n, sizeof *out->distance);
        status = out->reach && out->distance ? MIKAN_DISTANCES : MIKAN_NO_MEMORY;
        for (uint64_t v = 0; status == MIKAN_DISTANCES && v < n; ++v) {
            out->reach[v] = (uint8_t)mikan_get_mark(marks, v);
            if (out->reach[v] && !mikan_get_label(labels, v, &out->distance[v]))
                status = MIKAN_INTERNAL;
        }
    }
    mikan_free_result(marks, labels, cycle);
    if (status != MIKAN_DISTANCES && status != MIKAN_NEGATIVE_CYCLE) mikan_result_free(out);
    return status;
}
