#!/usr/bin/env python3
"""Numbers for Appendix A, computed from the paper's definitions.

1. The block test (eq:block, eq:cut) on a mass profile, toy parameters.
2. An aligned search against Dijkstra and all simple paths.
3. The correction of the CallExample test (tests/batch_test.cpp) on coarse grids.
Prints the numbers and checks the stated properties."""
import heapq
from math import floor, log2

# ---- 1. block test -------------------------------------------------------
L, gamma, npeel, mu = 4, 2, 1, 1024
def delta(x): return floor(log2(mu / x))
beta = [40, 41, 43, 46, 50, 55, 61, 68,          # block 0: 40 -> 76
        76, 79, 82, 85, 88, 91, 94, 97,          # block 1: 76 -> 100
        100, 102, 104, 108, 109, 109, 110, 110,  # block 2: 100 -> 110
        110]
blk = 4 * gamma
print(f"block test: L={L} gamma={gamma} npeel={npeel} mu={mu}")
j = 0
while j + blk < len(beta):
    a, z = beta[j], beta[j + blk]
    if 8 * z >= mu:
        print("% heavy at", j); break
    allow = a * gamma * delta(z) // (12 * npeel * L)
    ok = z - a <= allow
    print(f"block {j//blk}: shells {j}..{j+blk}, a={a}, z={z}, growth={z-a}, "
          f"delta(z)={delta(z)}, allowance={allow}"
          f" -> {'accepted' if ok else 'rejected'}")
    if ok:
        for i in range(j + gamma, j + 3 * gamma):
            inc, lim = beta[i+1] - beta[i], beta[i] * delta(beta[i]) / (24 * L)
            print(f"   i={i}: beta_i={beta[i]}, increment={inc}, limit={lim:.2f} "
                  f"-> {'CUT' if inc <= lim else 'no'}")
            if inc <= lim:
                cut = i
                w = beta[i+gamma] - beta[i-gamma]
                print(f"   window check: beta[{i+gamma}]-beta[{i-gamma}]={w} <= "
                      f"{beta[i]*delta(beta[i])*gamma/(12*npeel*L):.2f}, z={z} <= 2beta_i={2*beta[i]}")
                assert w <= beta[i]*delta(beta[i])*gamma/(12*npeel*L) and z <= 2*beta[i]
                break
        break
    j += blk
assert cut == 19 and w == 7

# ---- 2. aligned search ---------------------------------------------------
def gr(w):
    g = 1
    while 2 * g <= w / 2: g *= 2
    return g
def oplus(r, w): return gr(w) * ((r + w) // gr(w))
assert [gr(w) for w in range(0, 17)] == [1,1,1,1,2,2,2,2,4,4,4,4,4,4,4,4,8]

edges = {  # an out-search from s; non-negative lengths
    's': [('v1', 3), ('v2', 9)],
    'v1': [('v2', 5), ('v3', 11)],
    'v2': [('v3', 6), ('v4', 2)],
    'v3': [('v5', 7)],
    'v4': [('v3', 3), ('v5', 13)],
    'v5': [],
}
def search(step, omit=None):
    lab, pq, done, order = {'s': 0}, [(0, 's')], set(), []
    while pq:
        r, u = heapq.heappop(pq)
        if u in done: continue
        done.add(u); order.append((u, r))
        for v, w in edges[u]:
            if v == omit: continue
            q = step(r, w)
            if v not in lab or q < lab[v]:
                lab[v] = q; heapq.heappush(pq, (q, v))
    return lab, order
exact, _ = search(lambda r, w: r + w)
aligned, order = search(oplus)
reduced, _ = search(oplus, omit='v1')
assert reduced == {'s': 0, 'v2': 8, 'v3': 13, 'v4': 10, 'v5': 20}
assert all(aligned[v] <= reduced[v] for v in reduced)
print("% aligned search")
for u, r in order:
    props = []
    for v, w in edges[u]:
        props.append(f"{v}: {r}+{w}={r+w} -> {oplus(r,w)} (grain {gr(w)})")
    print(f"settle {u} at {r}; proposals: " + "; ".join(props))
print("vertex & exact & aligned")
for v in sorted(exact):
    print(f"{v} & {exact[v]} & {aligned[v]}")
    assert aligned[v] <= exact[v] <= 2 * aligned[v] + 0  # Stretch, two-sided
# Edges: label(v) <= label(u) (+) w <= label(u) + w for every edge
for u in edges:
    for v, w in edges[u]:
        assert aligned[v] <= oplus(aligned[u], w) <= aligned[u] + w
# Order: settled labels are non-decreasing
assert [r for _, r in order] == sorted(r for _, r in order)
# The aligned label is the least label of a walk (brute force over paths;
# arrival is non-decreasing in departure, so cycles never help).
def walks(u, r, length, seen, path):
    yield u, r, length, path
    for v, w in edges[u]:
        if v not in seen:
            yield from walks(v, oplus(r, w), length + w, seen | {v}, path + [v])
best = {}
for v, r, length, path in walks('s', 0, 0, {'s'}, ['s']):
    if v not in best or r < best[v][0]: best[v] = (r, length, path)
for v in exact:
    assert best[v][0] == aligned[v], v
    print(f"{v}: least label {best[v][0]} by walk {'-'.join(best[v][2])} of length {best[v][1]}")

# ---- 3. one complete correction -----------------------------------------
n = 448
arcs = [(i, i + 1, 8) for i in range(n - 1)] + [
    (1, 0, -2), (2, 1, -2), (4, 3, -2), (0, 3, 2), (0, 4, 2)]
arcs.sort(key=lambda e: e[0])  # increasing tails, stable within each row
mass = [1] * n
for u, v, c in arcs:
    mass[u] += 1
    mass[v] += 1
total = sum(mass)
D = 4 * n // 32
N = total.bit_length() + 2
limit = total // 16
assert (total, D, N, limit) == (1352, 56, 13, 84)
assert mass == [5, 5, 4, 5, 5] + [3] * 442 + [2]
assert [D * i // (8 * N) for i in (1, 2, 3, 8)] == [0, 1, 1, 4]

trial = [0] * n
for expected in ([-2, -2, 0, -2, 0], [-4, -2, 0, -2, 0]):
    for u, v, c in arcs:
        trial[v] = min(trial[v], trial[u] + c)
    assert trial == expected + [0] * (n - 5)

# The first out-ball has two records of label 2 besides its center.
# All later centers have only length-8 arcs to remaining vertices.
assert sum(mass[i] for i in (0, 3, 4)) == 15
assert sum(mass[:3]) == 14
assert (total // 15).bit_length() - 1 == 6
assert all(c == 8 for u, v, c in arcs if 0 < u < v)
removed = 0
volumes = [total]
counts = []
while volumes[-1] > limit:
    start = removed
    while 4 * sum(mass[start:removed]) < volumes[-1]:
        assert 8 * mass[removed] < volumes[-1]
        removed += 1
    volumes.append(sum(mass[removed:]))
    counts.append(removed - start)
assert volumes == [1352, 1013, 758, 566, 422, 314, 233, 173, 128, 95, 71]
assert counts == [110, 85, 64, 48, 36, 27, 20, 15, 11, 8]
print("division masses", volumes, "singletons", counts, "calls", removed + 2)


def merge(pieces, labels):
    # Compute the closure directly over all non-increasing pairs of
    # colors. The reference uses shifted prices and a bucket queue.
    colors = {v: [] for piece in pieces for v in piece}
    for i, piece in enumerate(pieces):
        for v in piece:
            colors[v].append(i)
    internal = [(u, v, c) for u, v, c in arcs if u in colors and v in colors]
    down = [((u, i), (v, j), c) for u, v, c in internal
            for i in colors[u] for j in colors[v] if i >= j]
    for _ in range(len(colors)):
        copies = {(v, j): labels[v] for v in colors for j in colors[v]}
        for _ in range(len(copies)):
            before = copies.copy()
            for p, q, c in down:
                copies[q] = min(copies[q], copies[p] + c)
            if copies == before:
                break
        else:
            raise AssertionError("negative copy cycle")
        closed = {v: min(copies[v, j] for j in colors[v]) for v in colors}
        labels = closed.copy()
        for u, v, c in internal:
            labels[v] = min(labels[v], closed[u] + c)
        yield closed, labels
        if labels == closed:
            return
    raise AssertionError("merge failed")


peel = list(merge([[3], [4]], {3: 0, 4: 0}))
assert peel == [({3: -2, 4: 0}, {3: -2, 4: 0})]
pieces = [[i] for i in range(removed)] + [range(removed, n)]
pieces.insert(1, [3, 4])
rounds = list(merge(pieces, dict.fromkeys(range(n), 0)))
prefixes = [[[state[v] for v in range(5)] for state in r] for r in rounds]
result = [-4, -2, 0, -4, -2]
assert prefixes == [[[-4, -2, 0, -2, 0], [-4, -2, 0, -2, -2]], [result, result]]
assert all(state[v] == 0 for r in rounds for state in r for v in range(5, n))
print("peel", peel, "whole region", prefixes)
print("% all checks passed")
