#!/usr/bin/env python3
"""Differential smoke tests for the public Mikan executable once linked."""

from argparse import ArgumentParser
from pathlib import Path
import random
import subprocess


MIN_I64 = -(1 << 63)
MAX_I64 = (1 << 63) - 1
MAX_U64 = (1 << 64) - 1
CLASS = 1 << 32


def in_class(n, src, arcs):
    """input32 of proof/llvm_run/Witness_ABI.thy."""
    largest = max([0] + [max(u, v, abs(w)) for u, v, w in arcs])
    return n + len(arcs) + src + 8 + largest < CLASS


def reference(n, src, arcs):
    if not 0 <= src < n or any(not (0 <= u < n and 0 <= v < n) for u, v, _ in arcs):
        return "invalid"
    dist = [None] * n
    dist[src] = 0
    for _ in range(n - 1):
        changed = False
        for u, v, w in arcs:
            if dist[u] is not None and (dist[v] is None or dist[u] + w < dist[v]):
                dist[v] = dist[u] + w
                changed = True
        if not changed:
            break
    if any(dist[u] is not None and (dist[v] is None or dist[u] + w < dist[v])
           for u, v, w in arcs):
        return "negative cycle"
    return " ".join("inf" if d is None else str(d) for d in dist)


def check_witness(n, src, arcs, actual):
    """Require a simple cycle from the input and certify its exact mean."""
    header, *lines = actual.splitlines() or [""]
    k = len(lines)
    if header != f"negative cycle {k}" or not 1 <= k <= n:
        return False
    try:
        cycle = [tuple(map(int, line.split())) for line in lines]
    except ValueError:
        return False
    if not set(cycle) <= set(arcs):
        return False
    starts = {a[0] for a in cycle}
    if len(starts) != k or any(a[1] != b[0] for a, b in zip(cycle, cycle[1:] + cycle[:1])):
        return False
    total = sum(w for _, _, w in cycle)
    if total >= 0:
        return False
    # A reachable cycle has smaller mean iff a reachable cycle has
    # negative total after subtracting total/k from every weight.
    shifted = [(u, v, k * w - total) for u, v, w in arcs]
    distances = reference(n, src, shifted)
    return (distances != "negative cycle"
            and all(distances.split()[u] != "inf" for u in starts))


def cases(count):
    yield "empty-invalid", 0, 0, []
    yield "isolated-source", 1, 0, []
    yield "invalid-source", 3, 3, [(0, 1, 5)]
    yield "invalid-endpoint", 3, 0, [(1, 3, -1)]
    yield "self-loop", 1, 0, [(0, 0, -1)]
    yield "parallel-cycle", 3, 2, [(2, 0, 4), (0, 1, -1), (0, 1, -9), (0, 1, -9), (1, 0, 0)]
    yield "fractional-mean", 6, 0, [
        (0, 1, 0), (1, 2, -2), (2, 0, 1), (0, 3, 9), (3, 4, -1), (4, 3, 0),
        (5, 5, -(CLASS - 22))
    ]
    yield "mean-tie", 4, 1, [(1, 2, 0), (2, 1, -2), (1, 3, 0), (3, 3, -1)]
    yield "zero-cycle", 4, 3, [(3, 1, -10), (1, 3, 10)]
    yield "parallel-arcs-and-unreachable", 5, 0, [(0, 1, 9), (0, 1, 1), (1, 2, -4), (2, 3, 5)]
    yield "reachable-negative-cycle", 4, 0, [(0, 1, -3), (1, 2, 1), (2, 1, -2)]
    yield "unreachable-negative-cycle", 4, 0, [(0, 1, -3), (2, 3, 1), (3, 2, -2)]
    # The boundary of the input class, with distances beyond 32 bits.
    yield "class-largest-weight", 2, 0, [(0, 1, -(CLASS - 12))]
    yield "class-largest-loop", 1, 0, [(0, 0, -(CLASS - 11))]
    yield "class-negative-distance", 3, 0, [(0, 1, -(CLASS - 14)), (1, 2, -(CLASS - 14))]
    yield "class-positive-distance", 3, 0, [(0, 1, CLASS - 14), (1, 2, CLASS - 14)]
    yield "outside-weight", 2, 0, [(0, 1, -(CLASS - 11))]
    yield "outside-endpoint", 3, 0, [(0, MAX_U64, 1)]
    yield "outside-source", 1, MAX_U64, []
    yield "outside-int64-weights", 2, 1, [(0, 1, MIN_I64), (1, 0, MAX_I64)]
    yield "outside-vertex-count", CLASS, 0, []
    yield "beyond-leaf-size", 20, 0, [(u, u + 1, (-1)**u * (u + 1)) for u in range(19)]
    n = 96
    potential = [(-1)**v * (v**2 + v) for v in range(n)]
    yield "larger-mixed-sign-cyclic", n, 0, [
        (u, v, potential[v] - potential[u] + k)
        for u in range(n) for k, v in enumerate(((u + 1) % n, (u + 11) % n, (u - 7) % n))
    ]
    yield "long-negative-cycle", n, n // 2, [
        (u, (u + 1) % n, -int(u == n - 1)) for u in range(n)
    ]
    rng = random.Random(846513)
    for i in range(count):
        n = rng.randint(3, 17)
        dag = i % 2
        possible = [(u, v) for u in range(n) for v in range(n) if not dag or u < v]
        darts = [(*rng.choice(possible), rng.randint(-20, 30)) for _ in range(3 * n)]
        yield f"random-{i:02d}", n, rng.randrange(n), darts


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--random", type=int, default=8)
    parser.add_argument("--timeout", type=float, default=30)
    args = parser.parse_args()
    suite = list(cases(args.random))
    for name, n, s, arcs in suite:
        data = "\n".join([f"{n} {len(arcs)} {s}", *(f"{u} {v} {w}" for u, v, w in arcs)]) + "\n"
        expected = reference(n, s, arcs) if in_class(n, s, arcs) else "outside the class"
        result = subprocess.run([str(args.executable.resolve())], input=data, capture_output=True,
                                text=True, timeout=args.timeout, check=False)
        actual = result.stdout.strip()
        if expected == "outside the class":
            if result.returncode != 4 or actual:
                raise SystemExit(f"{name}: expected rejection, got {actual!r} "
                                 f"(exit {result.returncode})")
            continue
        matches = (check_witness(n, s, arcs, actual)
                   if expected == "negative cycle" else actual == expected)
        if result.returncode or not matches:
            raise SystemExit(f"{name}: expected {expected!r}, got {actual!r} (exit {result.returncode})"
                             f"\n{result.stderr}\nInput:\n{data}")
    rejected = ["-1 0 1", f"{1 << 64} 0 0", "1 0 0 trailing", "2 1 0 0 1",
                f"1 1 0 0 0 {MAX_I64 + 1}", f"1 1 0 0 0 {MIN_I64 - 1}",
                "0" * 129 + " 0 0", "1 0\x00 0"]
    for data in rejected:
        result = subprocess.run([str(args.executable.resolve())], input=data, capture_output=True,
                                text=True, timeout=args.timeout, check=False)
        if result.returncode != 2 or result.stdout:
            raise SystemExit(f"Bad input handling for {data!r} (exit {result.returncode})")
    print(f"Mikan CLI passed {len(suite)} graph tests and rejected {len(rejected)} malformed inputs.")


if __name__ == "__main__":
    main()
