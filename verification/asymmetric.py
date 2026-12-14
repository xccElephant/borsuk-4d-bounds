"""Asymmetric score escape on the example in the appendix.
All cuts, including their selection, are exact and can be replayed offline.
"""

from itertools import product
from math import isqrt

from large import Q, cell_clip, complete, dot, sqlo, to_int

scores = [
    [
        [633248, 24380, 341328, -714640, 36774],
        [-51092, 911509, -397938, -94354, -6034],
        [-59859, -932638, -445689, -131487, -25645],
        [-953327, -16305, 355186, 161074, -50394],
        [431030, 13055, 147113, 779407, 45299],
    ],
]


def balls(r, h, epsilon):
    g = 1 - 2 * r
    mu = g / 2 + h * h / (g + 2 * h * h)
    nu = (1 - 2 * mu - g) / 2
    rho = g / mu - 1
    delta = g / nu - 1
    c = sqlo(1 / (8 + 4 * delta))
    k = sqlo((1 - delta) / 4)
    T = h * (1 / mu - 1)
    assert 0 < delta < 1 and 0 < rho < 1
    # Each rounded center differs from its ideal one by < 3e-10.
    centers = [
        (Q(".5"), 0, c, -h),
        (0, k, -(1 + delta) * c, -h),
        (0, -k, -(1 + delta) * c, -h),
        (-Q(".5"), 0, c, -h),
        (rho / 2, 0, rho * c, T),
    ]
    out = [((0, 0, 0, 0), (sqlo(r) + epsilon + Q(1, 10**9)) ** 2)]
    return out + [(x, (1 + epsilon + Q(1, 10**9)) ** 2) for x in centers]


def cube():
    V = {}
    for b in product([0, 1], repeat=4):
        V[(*[2 * i - 1 for i in b], 1)] = sum(1 << (2 * i + v) for i, v in enumerate(b))
    rows = []
    for i in range(4):
        for s in [-1, 1]:
            rows.append((*[s * int(i == j) for j in range(4)], -1))
    return V, rows


def tangent(p, b):
    c, r = b
    L = 100000
    y = tuple(Q((2 * x * L + p[-1]) // (2 * p[-1]), L) for x in p[:4])
    return to_int((*[2 * (x - z) for x, z in zip(y, c)], dot(c, c) - dot(y, y) - r))


def solve(S, j, B):
    stop = Q(".9998")
    V, rows = cube()

    def clip(h):
        nonlocal V
        V = cell_clip(V, h, 1 << len(rows))
        rows.append(h)
        assert V

    for i, s in enumerate(S):
        if i != j:
            clip(tuple(a - b for a, b in zip(s, S[j])))
    L = 10**7
    for _ in range(120):
        P = list(V)
        # floor each coordinate; Euclidean rounding error of a difference <= 2/L.
        X = [tuple(x * L // p[-1] for x in p[:4]) for p in P]
        peaks = []
        for i, (a, b, c, d) in enumerate(X):
            if i == 0:
                continue
            top = 0
            other = 0
            for k, (x, y, z, t) in enumerate(X[:i]):
                q = (a - x) ** 2 + (b - y) ** 2 + (c - z) ** 2 + (d - t) ** 2
                if q > top:
                    top, other = q, k
            peaks.append((top, i, other))
        peaks.sort(reverse=True)
        up = Q(isqrt(peaks[0][0]) + 3, L)
        if up < stop:
            complete(V, rows, 4)
            print(
                "cell",
                j,
                "cuts",
                len(rows),
                "vertices",
                len(V),
                "D <=",
                str(up),
                flush=True,
            )
            return up
        before = len(rows)
        for _, i, k in peaks[:12]:
            for p in (P[i], P[k]):
                if p not in V:
                    continue
                A = [tangent(p, b) for b in B]
                for row in A:
                    if dot(row, p) > 0 and row not in rows:
                        clip(row)
        if len(rows) == before:
            raise AssertionError(("stalled", j, up))
    raise AssertionError("refinement exhausted")


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    r, h, eps = Q(".3655"), Q(".038"), Q(".0001")
    B = balls(r, h, eps)
    assert B[0][1] < 1
    up = max(solve(scores[0], j, B) for j in range(5))
    assert up <= Q(".9991642")
    print("ASYMMETRIC PASS: maximum diameter <=", up)


if __name__ == "__main__":
    main()
