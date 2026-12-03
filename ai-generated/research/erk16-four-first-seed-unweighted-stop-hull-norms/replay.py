"""Exact rational norms for weighted RK16-derived unweighted stop hulls."""

from fractions import Fraction as F
from itertools import permutations
from math import gcd

ZERO = (F(0), F(0))
ONE = (F(1), F(0))
X = (F(0), F(1))


def scalar(a):
    return F(a), F(0)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale(a, k):
    return a[0] * k, a[1] * k


def mul(a, b):
    return (
        a[0] * b[0] - F(3, 5) * a[1] * b[1],
        a[0] * b[1] + a[1] * b[0] + F(3, 2) * a[1] * b[1],
    )


def norm(a):
    return a[0] ** 2 + F(3, 2) * a[0] * a[1] + F(3, 5) * a[1] ** 2


def inv(a):
    k = norm(a)
    return (a[0] + F(3, 2) * a[1]) / k, -a[1] / k


def cpower(a, n):
    ans = ONE
    while n:
        if n & 1:
            ans = mul(ans, a)
        a = mul(a, a)
        n //= 2
    return ans


def pa(*ps):
    out = {}
    for p in ps:
        for k, a in p.items():
            out[k] = add(out.get(k, ZERO), a)
    return {k: a for k, a in out.items() if a != ZERO}


def pm(a, b):
    out = {}
    for i, c in a.items():
        for j, d in b.items():
            out[i + j] = add(out.get(i + j, ZERO), mul(c, d))
    return {k: a for k, a in out.items() if a != ZERO}


def ps(a, b):
    return {k: d for k, c in a.items() if (d := mul(c, b)) != ZERO}


def pre(f, g):
    f = f.copy()
    n = max(g)
    k = inv(g[n])
    while f and (m := max(f)) >= n:
        d = scale(mul(f[m], k), -1)
        f = pa(f, {i + m - n: mul(c, d) for i, c in g.items()})
    return f


def res(f, g):
    """Euclidean recurrence for the ordinary fixed-degree Sylvester value."""
    a = ONE
    while True:
        if not g:
            return ZERO
        m, n = max(f), max(g)
        if n == 0:
            return mul(a, cpower(g[0], m))
        if (m * n) % 2:
            a = scale(a, -1)
        if m < n:
            f, g = g, f
            continue
        r = pre(f, g)
        if not r:
            return ZERO
        a = mul(a, cpower(g[n], m - max(r)))
        f, g = g, r


def pdet(M):
    size = len(M)
    terms = []
    for perm in permutations(range(size)):
        a = {0: ONE}
        for i, j in enumerate(perm):
            a = pm(a, M[i][j])
        if sum(perm[i] > perm[j] for i in range(size) for j in range(i + 1, size)) % 2:
            a = ps(a, scalar(-1))
        terms.append(a)
    return pa(*terms)


def strip(a):
    a = abs(a)
    for p in (2, 3, 5, 7, 11, 13):
        while a and a % p == 0:
            a //= p
    return a


def hankel(hull_degree, root_one):
    a = add(scale(X, 5), scalar(6))
    b = add(scale(X, 30), scalar(-28))
    q = [
        add(scale(a, j), scale(b, k))
        for j, k in zip((-1, 12, -30, 20, 0), (1, -20, 90, -140, 70))
    ]
    xp = add(ONE, X)
    if root_one:
        # Coefficients of (Y-1)(Y-v)(Y-v*x) in ascending Y.
        base = ({2: scale(X, -1)}, {1: xp, 2: X}, {0: scalar(-1), 1: scale(xp, -1)}, {0: ONE})
    else:
        # Coefficients of (Y-v)(Y-v*x) in ascending Y.
        base = ({2: X}, {1: scale(xp, -1)}, {0: ONE})
    kmax = 11 - hull_degree
    columns = hull_degree - len(base) + 2
    moments = [
        pa(
            *(
                {n + 4 - i: scale(mul(q[i], c), F(1, k + i + j + 1)) for n, c in p.items()}
                for i in range(5)
                for j, p in enumerate(base)
            )
        )
        for k in range(kmax + columns)
    ]
    return [[moments[i + j] for j in range(columns)] for i in range(kmax + 1)]


def realmod(a, prime):
    return a.numerator * pow(a.denominator, -1, prime) % prime


def evaluate(a, x, prime):
    return (realmod(a[0], prime) + x * realmod(a[1], prime)) % prime


def cold_sylvester(f, g, x, prime):
    """Direct determinant modulo a split place, keeping the nominal degrees."""
    m, n = max(f), max(g)
    aa = [evaluate(f.get(i, ZERO), x, prime) for i in range(m, -1, -1)]
    bb = [evaluate(g.get(i, ZERO), x, prime) for i in range(n, -1, -1)]
    M = [[0] * i + aa + [0] * (n - 1 - i) for i in range(n)]
    M += [[0] * i + bb + [0] * (m - 1 - i) for i in range(m)]
    det = 1
    for j in range(m + n):
        k = next((k for k in range(j, m + n) if M[k][j]), None)
        if k is None:
            return 0
        if k != j:
            M[j], M[k] = M[k], M[j]
            det = -det
        pivot = M[j][j]
        det = det * pivot % prime
        u = pow(pivot, -1, prime)
        for k in range(j + 1, m + n):
            a = M[k][j] * u % prime
            if a:
                for i in range(j + 1, m + n):
                    M[k][i] = (M[k][i] - a * M[j][i]) % prime
                M[k][j] = 0
    return det % prime


def check(hull_degree, root_one, rows, expected_degree, expected_bits):
    H = hankel(hull_degree, root_one)
    cols = len(H[0])
    ref = pdet(H[:cols])
    assert max(ref) == expected_degree
    c = 0
    for row, bits in zip(rows, expected_bits, strict=True):
        p = pdet([H[i] for i in row])
        assert max(p) == expected_degree
        r = res(ref, p)
        assert r != ZERO
        assert all(strip(a.denominator) == 1 for a in r)
        N = norm(r)
        assert strip(N.denominator) == 1
        a = strip(N.numerator)
        assert a.bit_length() == bits
        c = gcd(c, a)
        for prime, roots in ((107, (10, 45)), (109, (20, 36))):
            for x in roots:
                assert (10*x*x-15*x+6) % prime == 0
                assert evaluate(r, x, prime) == cold_sylvester(ref, p, x, prime)
    assert c == 1
    print(f"hull degree {hull_degree}, known root one {root_one}, "
          f"matrix {len(H)}x{cols}, degree-{expected_degree} minors, stripped gcd {c}")


if __name__ == "__main__":
    check(5, True, ((0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6), (0, 2, 3)),
          18, (1163, 1246, 1294, 1312, 1158))
    check(6, True, ((0, 1, 2, 4), (0, 1, 2, 5), (0, 1, 3, 4)),
          24, (2053, 2158, 2110))
    check(5, False, ((0, 1, 2, 4), (0, 1, 2, 5), (0, 1, 2, 6), (0, 1, 3, 4)),
          24, (2057, 2184, 2251, 2224))
    print("direct Sylvester checks at both split places passed")
