"""Standalone exact Borsuk four-space upper-band certificate.
All arithmetic decisions are integer or Fraction comparisons. See the paper for the mathematical reduction.
"""

import json
import math
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as Q
from functools import lru_cache
from io import StringIO
from itertools import combinations, pairwise, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")


# Independent verification of the final vertex lists
def det(rows):
    A = [list(r) for r in rows]
    n = len(A)
    sign = 1
    old = 1
    for i in range(n - 1):
        if not A[i][i]:
            k = next((j for j in range(i + 1, n) if A[j][i]), None)
            if k is None:
                return 0
            A[k], A[i] = A[i], A[k]
            sign *= -1
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                A[j][k], remainder = divmod(A[j][k] * A[i][i] - A[j][i] * A[i][k], old)
                assert remainder == 0
        old = A[i][i]
    return sign * A[-1][-1]


def complete(V, rows, d):
    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    # Recompute incidence without using the clipper masks. The homogeneous
    # points must be distinct primitive vertices, not merely feasible points.
    assert all(len(h) == d + 1 and all(type(x) is int for x in h) for h in rows)
    A = [r[:-1] for r in rows]
    incidence = []
    count = Counter()
    for p in V:
        assert len(p) == d + 1 and p[-1] > 0 and all(type(x) is int for x in p)
        b = [dot(p, h) for h in rows]
        assert max(b) <= 0
        tight = [i for i, y in enumerate(b) if y == 0]
        assert math.gcd(*p) == 1
        assert any(det([A[i] for i in B]) for B in combinations(tight, d))
        incidence.append(tight)
        count.update(combinations(tight, d - 1))
    assert incidence
    for tight in incidence:
        for B in combinations(tight, d - 1):
            if count[B] > 1:
                continue
            ray = [
                (-1) ** j * det([A[i][:j] + A[i][j + 1 :] for i in B]) for j in range(d)
            ]
            if not any(ray):
                continue
            signs = [dot(A[i], ray) for i in tight]
            assert min(signs) < 0 < max(signs), ("missing edge", tight, B)
    return len(incidence)


# Integer slicing of sorted-coordinate chambers, in four dimensions.
def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def normalize(h):
    g = math.gcd(*h)
    return tuple(z // g for z in h)


def to_int(h):
    d = math.lcm(*(x.denominator for x in h))
    return normalize(tuple(int(x * d) for x in h))


def box(lower=Q(-1, 2), upper=Q(1)):
    V = {}
    for b in product([0, 1], repeat=4):
        p = (*b[:3], (lower, upper)[b[3]], 1)
        V[to_int(p)] = sum(1 << (2 * i + v) for i, v in enumerate(b))
    return V


def cell_clip(V, h, bit):
    # Distinct vertices on an edge of a full-dimensional 4-polytope share
    # at least 3 tight rows. The common face of adjacent vertices contains no third vertex.
    pos = []
    neg = []
    W = {}
    for p, m in V.items():
        a = dot(p, h)
        if a > 0:
            pos.append((p, m, a))
        elif a < 0:
            neg.append((p, m, a))
            W[p] = m
        else:
            W[p] = m | bit
    for p, m, a in pos:
        for q, n, b in neg:
            shared = m & n
            if (
                shared.bit_count() >= 3
                and sum((r & shared) == shared for r in V.values()) == 2
            ):
                v = normalize(tuple(a * y - b * x for x, y in zip(p, q)))
                assert v[-1] > 0 and dot(v, h) == 0
                W[v] = W.get(v, 0) | shared | bit
    return W


def matv(M, x):
    return tuple(dot(a, x) for a in M)


H = ((3, 2, 1, 0), (-1, 2, 1, 0), (-1, -2, 1, 0), (-1, -2, -3, 0), (0, 0, 0, 4))
B = ((3, 2, 1, 0), (2, 4, 2, 0), (1, 2, 3, 0), (0, 0, 0, 4))  # H^t H/4
reverse = ((3, 2, 1, 0, 4), (0, 3, 2, 1, 4))


def cell_worst(V, c):
    G = [(p, matv(H, p)) for p in V]
    hi, den = 0, 1
    pair = None
    for i, (p, x) in enumerate(G):
        for q, y in G[: i + 1]:
            m = sum(
                (x[j] * q[-1] - y[k] * p[-1]) ** 2 for j, k in enumerate(reverse[c])
            )
            n = (4 * p[-1] * q[-1]) ** 2
            if m * den > hi * n:
                hi, den, pair = m, n, (p, q)
    return Q(hi, den), pair


def tangent(v, f, L=10000):
    # Q(g,t)=u^t B u/4. Tangent to Q+f at n/L.
    d = v[-1]
    n = tuple((2 * L * x + d) // (2 * d) for x in v[:4])
    y = matv(B, n)
    return to_int(
        tuple(
            a + b * 4 * L * L for a, b in zip((*[2 * L * t for t in y], -dot(n, y)), f)
        )
    )


def verify(
    F, theta, c, target=Q(9999, 10000), lower=Q(-1, 2), upper=Q(1), verbose=False
):
    sign = 1 - 2 * c
    cut = to_int(tuple(sign * t for t in (*theta[:3], -1, theta[3])))
    V = cell_clip(box(lower, upper), cut, 1 << 8)
    used = [cut]
    while len(used) < 250:
        d, pair = cell_worst(V, c)
        if d < target:
            rows = []
            for j in range(4):
                v = tuple(int(k == j) for k in range(4))
                rows.append(to_int((*[-a for a in v], lower if j == 3 else 0)))
                rows.append(to_int((*v, -upper if j == 3 else -1)))
            complete(V, rows + used, 4)
            print(
                "central" if c == 0 else "lateral",
                "cuts",
                len(used),
                "vertices",
                len(V),
                "max d^2",
                str(d),
                "ceil d*1e9",
                math.isqrt((d.numerator * 10**18) // d.denominator) + 1,
                flush=True,
            )
            return d
        change = False
        for v in pair:
            for f in F:
                h = tangent(v, f)
                if dot(v, h) > 0 and h not in used:
                    V = cell_clip(V, h, 1 << (8 + len(used)))
                    assert V
                    used.append(h)
                    change = True
        if not change:
            if verbose:
                print("stalled", float(d), pair)
            raise AssertionError("Need a different partition or finer tangents")
    raise AssertionError("Too many refinements")


def sqrt_bounds(x, n=10**10):
    assert x >= 0
    x = Q(x)
    y = math.isqrt(x.numerator * n * n // x.denominator)
    return Q(y, n), Q(y + 1, n)


def run(F, theta, target=Q("0.9999"), lower=Q("-.5"), upper=Q(1)):
    theta = tuple(map(Q, theta.split()))
    assert len(theta) == 4
    return max(verify(F, theta, c, target, lower, upper, True) for c in [0, 1])


def parts(n, m=6):
    if m == 1:
        yield (n,)
        return
    for i in range(n + 1):
        for z in parts(n - i, m - 1):
            yield (i, *z)


def sqlo(t):
    return sqrt_bounds(t)[0]


def sqhi(t):
    return sqrt_bounds(t)[1]


edges = list(combinations(range(4), 2))


@lru_cache(None)
def expected(count, j):
    # Sum of ordered products without replacement. Each factor is 4 P E.
    if not j:
        return tuple(int(i == k) for i in range(4) for k in range(4))
    out = [0] * 16
    for idx, (u, v) in enumerate(edges):
        w = count[idx]
        if w == 0:
            continue
        L = list(count)
        L[idx] -= 1
        X = expected(tuple(L), j - 1)
        for k in range(4):
            p = w * X[4 * v + k]
            q = w * X[4 * u + k]
            for i in range(4):
                out[4 * i + k] -= p + q
            out[4 * u + k] += 4 * p
            out[4 * v + k] += 4 * q
    return tuple(out)


@lru_cache(None)
def basis(N):
    # Coefficients conditioned on a multiset of N draws from six edges and zero.
    den = []
    co = Q(1)
    f = 1
    for j in range(1, N + 1):
        co *= Q(3 - 2 * j, 2 * j)
        f *= 4 * (N + 1 - j)
        den.append(co / (12 * f))
    # inner products with the first i coordinate partial sums.
    pol = [[] for _ in range(9)]
    for c in parts(N, 7):
        columns = [[] for _ in range(9)]
        for j in range(1, N + 1):
            M = expected(tuple(c[:6]), j)
            sums = [0] * 4
            for i in range(3):
                for k in range(4):
                    sums[k] += M[4 * i + k]
                a = 3 * (2 * j - 1) * sum(sums)
                for k in range(1, 4):
                    columns[3 * (k - 1) + i].append((12 // k) * sum(sums[-k:]) + a)
        for i in range(9):
            pol[i].append(tuple(columns[i]))
    expected.cache_clear()
    return den, [list(set(p)) for p in pol]


@lru_cache(None)
def costs(s, N):
    den, pol = basis(N)
    terms = [d * s ** (j + 1) for j, d in enumerate(den)]
    d = math.lcm(*(t.denominator for t in terms))
    y = [int(t * d) for t in terms]
    return [Q(max(sum(x * z for x, z in zip(row, y)) for row in p), d) for p in pol]


def slope(s, n, V, N):
    # s bounds total edge mass, n bounds ||PDP||, V bounds ||PDe||.
    assert 0 <= s < 1 and 0 <= n < 1
    C = costs(s, N)
    rem = 1 - sqlo(1 - n)
    inv = 1 / sqlo(1 - n)
    f = Q(1)
    for j in range(1, N + 1):
        f *= Q(3 - 2 * j, 2 * j)
        rem -= abs(f) * n**j
        inv -= 2 * j * abs(f) * n ** (j - 1)
    assert rem >= 0 and inv >= 0
    rows = []
    for k in range(1, 4):
        row = []
        for j in range(1, 4):
            err = sqhi(Q(j * (4 - j), 4)) * (rem * sqhi(Q(1, k) - Q(1, 4)) + inv * V)
            z = Q(j, 4) - Q(max(k + j - 4, 0), k) - C[3 * (k - 1) + j - 1] - err
            row.append(Q(math.floor(z * sqrt_bounds(2)[int(z < 0)] * 10**7), 10**7))
        rows.append(row)
    return rows


def data(l, u, a, b, N=5, extra=True):
    # Upper bounds for g, the total edge deficit, and the lightest weight.
    g = 1 - 2 * l
    d = Q(3, 8) - l + b * b
    s = 16 * d / (1 - 8 * d)
    mu = min(Q(1, 5), g / 2 + b * b / (g + 2 * b * b))
    t = a * (1 / mu - 1)
    yl = sqhi(u - t * t)
    n = s
    if a > 0:
        n = min(n, g * (sqhi(u) + a) / a - 1)
    V = n / 4
    F = [(0, 0, 0, 0, -u)]
    hbound = Q(".61") if u <= Q(".371") else Q(".625")
    for c in slope(s, n, V, N):
        F.append((*c, a + b, l - 1 - (b - a) * hbound))
    F.append((-sqhi(3) * yl, -2 * yl, -sqhi(3) * yl, -2 * t, l - 1))
    if extra:
        z = (g / mu - 1) / (4 * sqlo(2)) + yl * (1 - sqlo(1 - n)) * sqhi(Q(3, 4))
        if 2 * z < sqhi(3) * yl:
            F[-1] = (-sqhi(3) * yl, -2 * yl, -2 * z, -2 * t, l - 1)
    return F


def load(files):
    return [
        [Q(l), Q(u), Q(a), Q(b), t]
        for f in files
        for l, u, a, b, t in json.loads(Path(f).read_text())
    ]


def validate(rows, L=Q(".36635"), U=Q(".3884"), anchor=Q(".3641"), N=6):
    H = Q(".156")
    assert 16 * H * H > U and U < Q(".625") ** 2 and Q(".371") < Q(".61") ** 2
    assert 15 * U / 16 >= anchor
    assert 2 * H * H < (1 - 2 * U) ** 2
    assert all(L <= l < u <= U and 0 < a < b <= H for l, u, a, b, t in rows)
    R = sorted({L, U} | {x for v in rows for x in v[:2]})
    hs = sorted({Q(0), H} | {x for v in rows for x in v[2:4]})
    cnt = [0, 0, 0]
    for l, u in pairwise(R):
        for a, b in pairwise(hs):
            if l - b * b >= anchor:
                cnt[0] += 1
            elif 16 * a * a > u:
                cnt[1] += 1
            else:
                assert any(
                    x <= l <= u <= y and z <= a <= b <= w for x, y, z, w, t in rows
                ), (l, u, a, b)
                cnt[2] += 1
    print(
        "Boxes",
        len(rows),
        "subcells",
        sum(cnt),
        "anchor/unreachable/direct",
        cnt,
        flush=True,
    )
    d = Q(0)
    for i, (l, u, a, b, t) in enumerate(rows):
        F = data(l, u, a, b, N)
        assert 2 * u + u * sqhi(4 * u / 3) / sqlo(2) < 1
        f = StringIO()
        with redirect_stdout(f):
            v = run(F, t, lower=Q(-1), target=Q(".99997"))
        if v > d:
            d = v
            arg = (i, l, u, a, b, t)
            worst = f.getvalue()
    assert cnt == [91, 9, 230] and len(rows) == 149
    print("Peak", arg, worst)
    print(
        "exact max d2",
        d,
        "ceil D*1e9",
        math.isqrt(d.numerator * 10**18 // d.denominator) + 1,
    )
    return d


def criterion():
    # Only the three contact averages are used in the four-anchor test.
    F = data(Q(".3641"), Q(".375"), Q(0), Q(0), 6)[1:4]
    d = run(F, ".45379091 .4453461 .24497089 .00350339", target=Q(".99997"))
    assert d < Q(".999912490") ** 2
    return d


def controls():
    # Complete basis of elementary residual graphs for the column-sum norm.
    for bits in product((0, 1), repeat=6):
        rows = [0] * 4
        for m, (i, j) in zip(bits, edges):
            rows[i] += m
            rows[j] += m
        assert 4 * sum(r * r for r in rows) - sum(rows) ** 2 <= 12
    # Before assuming that the projected circumcentre lies inside the tetrahedron:
    # the full-system variance inequality excludes total deficit >=1.
    for x in (Q(0), Q(1, 5)):
        assert (1 - 2 * x) * (Q(3, 8) - Q(".36635")) + Q(3, 8) * x * x < Q(2, 75)
    assert 16 * Q(".156") ** 2 > Q(".3884")
    assert 2 * Q(".156") ** 2 < (1 - 2 * Q(".3884")) ** 2
    assert Q(3, 8) - Q(".3641") < (1 - 3 * (1 - 2 * Q(".3641"))) ** 2
    assert 4 * (1 - Q(".3641")) < 3


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    controls()
    d4 = criterion()
    rows = load([Path(__file__).resolve().parents[1] / "certificates" / "large.json"])
    d5 = validate(rows, L=Q(".36635"), anchor=Q(".3641"))
    d = max(d4, d5)
    assert d < Q(".999983828") ** 2
    print(
        "LARGE PASS: [0.36635, 0.4]; diameter ceiling in billionths:",
        math.isqrt(d.numerator * 10**18 // d.denominator) + 1,
    )


if __name__ == "__main__":
    main()
