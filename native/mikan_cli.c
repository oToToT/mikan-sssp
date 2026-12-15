/* Command line front end of the verified solver; see mikan.h.
 *
 * Input: n m source, then m triples (tail head weight).
 * Output: "invalid", or "negative cycle k" and the k arcs, or one distance or
 * "inf" per vertex. Exit status 2 for malformed input or lack of memory, 3 for
 * an internal error and 4 for an input outside the class input32. */
#include "mikan.h"

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int skip_space(void) {
    int c;
    do c = getchar(); while (isspace(c));
    return c;
}

static int read_token(char buf[128]) {
    int c = skip_space();
    size_t len = 0;
    while (c != EOF && !isspace(c)) {
        if (!c || len == 127) return 0;
        buf[len++] = (char)c;
        c = getchar();
    }
    buf[len] = '\0';
    return len != 0;
}

static int read_u64(uint64_t *out) {
    char buf[128], *end;
    if (!read_token(buf) || buf[0] == '-') return 0;
    errno = 0;
    uintmax_t v = strtoumax(buf, &end, 10);
    if (errno || end == buf || *end || v > UINT64_MAX) return 0;
    *out = (uint64_t)v;
    return 1;
}

static int read_i64(int64_t *out) {
    char buf[128], *end;
    if (!read_token(buf)) return 0;
    errno = 0;
    intmax_t v = strtoimax(buf, &end, 10);
    if (errno || end == buf || *end || v < INT64_MIN || v > INT64_MAX) return 0;
    *out = (int64_t)v;
    return 1;
}

int main(void) {
    uint64_t n, m, source;
    if (!read_u64(&n) || !read_u64(&m) || !read_u64(&source) ||
        m > SIZE_MAX / sizeof(struct mikan_arc)) {
        fputs("expected: n m source, then m triples (tail head weight)\n", stderr);
        return 2;
    }
    struct mikan_arc *arcs = m ? calloc((size_t)m, sizeof *arcs) : NULL;
    if (m && !arcs) {
        fputs("unable to allocate input graph\n", stderr);
        return 2;
    }
    for (uint64_t i = 0; i < m; ++i) {
        if (!read_u64(&arcs[i].tail) || !read_u64(&arcs[i].head) ||
            !read_i64(&arcs[i].weight)) {
            free(arcs);
            fputs("each arc needs two uint64 endpoints and one int64 weight\n", stderr);
            return 2;
        }
    }
    if (skip_space() != EOF || ferror(stdin)) {
        free(arcs);
        fputs("unexpected input after arcs\n", stderr);
        return 2;
    }
    struct mikan_result r;
    enum mikan_status status = mikan_solve(n, m, source, arcs, &r);
    free(arcs);
    int code = 0;
    switch (status) {
    case MIKAN_INVALID: puts("invalid"); break;
    case MIKAN_NEGATIVE_CYCLE:
        printf("negative cycle %" PRIu64 "\n", r.cycle_length);
        for (uint64_t i = 0; i < r.cycle_length; ++i)
            printf("%" PRIu64 " %" PRIu64 " %" PRId64 "\n",
                   r.cycle[i].tail, r.cycle[i].head, r.cycle[i].weight);
        break;
    case MIKAN_DISTANCES:
        for (uint64_t v = 0; v < n; ++v) {
            if (v) putchar(' ');
            if (r.reach[v]) printf("%" PRId64, r.distance[v]);
            else fputs("inf", stdout);
        }
        putchar('\n');
        break;
    case MIKAN_TOO_LARGE:
        fputs("outside the verified input class: n + m + source + 8 + largest endpoint or "
              "|weight| must be below 2^32\n", stderr);
        code = 4;
        break;
    case MIKAN_NO_MEMORY:
        fputs("out of memory\n", stderr);
        code = 2;
        break;
    default:
        fputs("the solver broke its contract\n", stderr);
        code = 3;
    }
    mikan_result_free(&r);
    return fflush(stdout) || ferror(stdout) ? 2 : code;
}
