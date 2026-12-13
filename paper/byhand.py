#!/usr/bin/env python3
"""Numbers for Appendix B, computed from the paper's definitions.

1. The block test (eq:block, eq:cut) on a mass profile, toy parameters.
2. An aligned search (eq. of r (+) w, Lemma 6.4) against Dijkstra.
Prints LaTeX table rows and checks the stated properties."""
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
    if 8 * z > mu:
        print("% heavy at", j); break
    allow = min(a, floor(a * gamma * delta(z) / (12 * npeel * L)))
    ok = z - a <= allow
    print(f"block {j//blk}: shells {j}..{j+blk}, a={a}, z={z}, growth={z-a}, "
          f"delta(z)={delta(z)}, allowance=min({a},{floor(a*gamma*delta(z)/(12*npeel*L))})={allow}"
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

# ---- 2. aligned search ---------------------------------------------------
def gr(w):
    g = 1
    while 2 * g <= w / 2: g *= 2
    return g
def oplus(r, w): return gr(w) * ((r + w) // gr(w))
assert [gr(w) for w in range(0, 17)] == [1,1,1,1,2,2,2,2,4,4,4,4,4,4,4,4,8]

edges = {  # an out-search from s; non-negative lengths
    's': [('a', 3), ('b', 9)],
    'a': [('b', 5), ('c', 11)],
    'b': [('c', 6), ('d', 2)],
    'c': [('e', 7)],
    'd': [('c', 3), ('e', 13)],
    'e': [],
}
def search(step):
    lab, pq, done, order = {'s': 0}, [(0, 's')], set(), []
    while pq:
        r, u = heapq.heappop(pq)
        if u in done: continue
        done.add(u); order.append((u, r))
        for v, w in edges[u]:
            q = step(r, w)
            if v not in lab or q < lab[v]:
                lab[v] = q; heapq.heappush(pq, (q, v))
    return lab, order
exact, _ = search(lambda r, w: r + w)
aligned, order = search(oplus)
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
print("% all checks passed")
