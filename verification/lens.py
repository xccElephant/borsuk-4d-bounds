"""A barrier to gap-only thresholds on an actual minimum-weight contact lens.
No floating point or external package. This is not a counterexample to Borsuk.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import isqrt

from large import H, dot, matv


def scaled_radical(x, z):
    N = 10**16
    t = isqrt((z.numerator * N * N) // z.denominator)
    assert 0 <= Q(t, N) ** 2 <= z < Q(t + 1, N) ** 2
    a, b = Q(t, N) * x, Q(t + 1, N) * x
    return min(a, b), max(a, b)


def check(r, h, scores):
    g = 1 - 2 * r
    mu = g / 2 + h * h / (g + 2 * h * h)
    nu = (1 - 2 * mu - g) / 2
    rho = g / mu - 1
    delta = g / nu - 1
    assert 0 < mu < min(nu, g) and 0 < rho < 1 and 0 < delta < 1
    S = r - h * h
    T = h * (1 / mu - 1)
    # Coordinates in orthogonal horizontal basis:
    # b1=(1/2,0,c), b4=(-1/2,0,c), b2=(0,k,-(1+delta)c), b3=(0,-k,-(1+delta)c).
    c2 = 1 / (8 + 4 * delta)
    k2 = (1 - delta) / 4
    assert Q(1, 4) + c2 == S == k2 + (1 + delta) ** 2 * c2
    assert rho * rho * S + T * T == r
    # Every contact is (bi,-h) except (rho*b1,T).
    sites = [
        (1, 0, 1, -h),
        (0, 1, -1 - delta, -h),
        (0, -1, -1 - delta, -h),
        (-1, 0, 1, -h),
        (rho, 0, rho, T),
    ]
    weights = [mu, nu, nu, g, mu]
    metric = [Q(1, 4), k2, c2, Q(1)]
    assert sum(weights) == 1 and all(dot(v, weights) == 0 for v in zip(*sites))
    # In this two-block example the diagonal inverse bound is attained
    # separately at each index with its own row sum. Check the heights of
    # all faces, so none of the anchor quadruples triggers the shortcut.
    for lam in weights:
        assert 0 < 2 * lam - g < 1
        h2 = g * (2 * lam - g) / (2 * (1 - 2 * lam + g))
        assert h2 >= h * h and r - h2 < Q(".3641")
    for i, j in combinations(range(5), 2):
        sq = sum(w * (x - y) ** 2 for w, x, y in zip(metric, sites[i], sites[j]))
        assert sq == 1 - {(0, 4): rho, (1, 2): delta}.get((i, j), 0)
    # Homogeneous input tuples are gap coordinates and vertical heights.
    A, B, C = [tuple(Q(k, 100000) for k in row) for row in scores]
    assert all(z[0] > 0 and min(z[:3]) >= 0 for z in (A, B, C))
    assert B[:3] == C[:3] and C[3] > B[3]

    def permute(z, order):
        v = matv(H, z)
        return tuple(v[i] / 4 for i in order)

    U = permute(A, [0, 1, 3, 2, 4])
    V = permute(A, [2, 3, 1, 0, 4])
    W = permute(B, [0, 3, 2, 1, 4])
    Z = permute(C, [3, 0, 2, 1, 4])
    minimum = Q(1)
    for p in (U, V, W, Z):
        x1, x2, x3, x4, t = p
        q = dot(p, p)
        assert sum(p[:4]) == 0 and q < r
        minimum = min(minimum, r - q)
        for ai, bi, ci, ti in sites:
            lo = (
                scaled_radical(ai * (x1 - x4), Q(1, 8))[0]
                + scaled_radical(bi * (x2 - x3), k2 / 2)[0]
                + scaled_radical(ci * (x1 + x4), c2)[0]
                + ti * t
            )
            slack = 1 - q - r + 2 * lo
            assert slack > 0
            minimum = min(minimum, slack)

    def d(p, q):
        return sum((a - b) ** 2 for a, b in zip(p, q))

    conflicts = [d(U, V), d(U, W), d(W, Z)]
    assert minimum >= Q(".000236196")
    assert conflicts == [Q("1.0002280436"), Q("1.0002266806"), Q("1.0366523404")]
    assert min(conflicts) > 1
    print("r", r, "h", h, "projected S", S, "weights", weights)
    print("min squared slack >= ", minimum, "forbidden squares", conflicts)
    print("floor slack in 1e-9 units", int(10**9 * minimum))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check(
        Q(".3655"),
        Q(".038"),
        [(23, 48714, 2529, 18445), (23, 0, 29899, -54606), (23, 0, 29899, 38000)],
    )
