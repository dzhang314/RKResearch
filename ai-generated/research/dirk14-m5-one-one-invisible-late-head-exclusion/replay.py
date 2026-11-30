#!/usr/bin/env python3
"""Exact original M5 late-head arithmetic.

The common fixed grid, earliest three-clean cut and Cramer basis are
from the byte-pinned M4 late-head program. The second cut here is a
different pair of quadratic (not affine) fits, on 1 and y data.
"""
from fractions import Fraction
from itertools import permutations
from math import comb, isqrt
try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat = None


D = [1, -27, 225, -825, 1485, -1287, 429]
G = [0] + D
GP = [i * G[i] for i in range(1, len(G))]


def leg(n):
    return [(-1)**(n+i) * comb(n, i) * comb(n+i, i) if i <= n else 0
            for i in range(8)]


H8 = [a+b for a, b in zip(leg(6), leg(7))]
H9 = [a-b for a, b in zip(leg(5), leg(7))]

# In order: six-read determinant, first four forward pivot, binary Sylvester.
EXPECTED = {
    1237: (793, 153, 766),
    1361: (242, 388, 1073),
    202751: (166469, 8012, 11557),
    202987: (123196, 102074, 12566),
}


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def exact_divrem(a, b):
    a, b = trim(map(Fraction, a)), trim(map(Fraction, b))
    assert b
    q = [Fraction(0)] * max(0, len(a)-len(b)+1)
    while len(a) >= len(b):
        k = len(a)-len(b)
        q[k] = a[-1]/b[-1]
        for j, z in enumerate(b):
            a[k+j] -= q[k]*z
        a = trim(a)
    return trim(q), a


def add(a, b):
    return [sum(x[i] for x in (a, b) if i < len(x))
            for i in range(max(len(a), len(b)))]


def scale(a, k):
    return [k*x for x in a]


def mul(a, b):
    out = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


assert not exact_divrem(add(H8, scale([0]+leg(7), -2)), D)[1]
assert not exact_divrem(add(scale(H9, 3), scale(mul([-1, 1], H8), -13)), D)[1]
assert [i*leg(7)[i] for i in range(1, 8)] == scale(D, 56)


def bareiss(rows):
    a = [r[:] for r in rows]
    n = len(a)
    prev, sign = 1, 1
    for j in range(n-1):
        k = next((k for k in range(j, n) if a[k][j]), None)
        if k is None:
            return 0
        if k != j:
            a[j], a[k] = a[k], a[j]
            sign = -sign
        piv = a[j][j]
        for i in range(j+1, n):
            for t in range(j+1, n):
                a[i][t], rem = divmod(a[i][t]*piv-a[i][j]*a[j][t], prev)
                assert rem == 0
            a[i][j] = 0
        prev = piv
    return sign*a[-1][-1]


def run(p, expected):
    assert p > 13 and all(p % n for n in range(2, isqrt(p)+1))
    assert D[-1] % p

    def inv(x):
        x %= p
        assert x
        return pow(x, -1, p)

    def ev(a, x):
        y = 0
        for z in reversed(a):
            y = (y*x+z) % p
        return y

    def prod(seq):
        c = 1
        for x in seq:
            c = c*x % p
        return c

    def hull(roots):
        h = [1]
        for x in roots:
            h = [z % p for z in mul(h, [-x, 1])]
        return h

    def diff(roots, r):
        return prod(r-x for x in roots if x != r)

    ivs = [0]+[inv(k) for k in range(1, 14)]

    def J(a, x, k=0):
        return sum(z*pow(x, j+k+1, p)*ivs[j+k+1]
                   for j, z in enumerate(a)) % p

    det_checks = 0

    def det(rows):
        nonlocal det_checks
        n = len(rows)
        assert n and all(len(r) == n for r in rows)
        reps = [[x % p for x in r] for r in rows]
        a = [r[:] for r in reps]
        c = 1
        for j in range(n):
            i = next((i for i in range(j, n) if a[i][j]), None)
            if i is None:
                c = 0
                break
            if i != j:
                a[j], a[i] = a[i], a[j]
                c = -c
            u = a[j][j]
            c = c*u % p
            iu = inv(u)
            for i in range(j+1, n):
                d = a[i][j]*iu % p
                for k in range(j+1, n):
                    a[i][k] = (a[i][k]-d*a[j][k]) % p
                a[i][j] = 0
        bf = bareiss(reps)
        assert c % p == bf % p
        if fmpz_mat is not None:
            assert int(fmpz_mat(reps).det()) == bf
        det_checks += 1
        return c % p

    roots = tuple(r for r in range(p) if ev(D, r) == 0)
    assert len(roots) == 6 and {0, 1}.isdisjoint(roots)
    assert [(D[-1]*x) % p for x in hull(roots)] == [x % p for x in D]
    assert all((1-x) % p in roots and ev(H8, x) and ev(GP, x) for x in roots)
    grid = (0, 1, *roots)
    beta = {r: J(hull(x for x in grid if x != r), 1)*inv(diff(grid, r)) % p
            for r in grid}
    assert all(beta.values())
    assert all(sum(v * pow(r, k, p) for r, v in beta.items()) % p == ivs[k+1]
               for k in range(13))
    assert sum(v*pow(r, 13, p) for r, v in beta.items()) % p == inv(14)
    weights = {r: beta[r]*ev(GP, r) % p for r in roots}
    unequal = []
    for a, r in permutations(roots, 2):
        quotient = [0]+scale(hull(x for x in roots if x != r), D[-1])
        assert [x % p for x in mul([-r, 1], quotient)] == [x % p for x in G]
        j = J(quotient, a)
        assert j
        unequal.append(j)

    def forward(a, b, c):
        f = [0, -a, 1]
        points = ((f, a, 0), (f, b, 0),
                  ([0]+f, a, ev(H8, a)), ([0]+f, b, ev(H8, b)),
                  (mul([-b, 1], f), c, ev(H8, c)))
        return [[J(f, x, k) for k in range(5)]+[u] for f, x, u in points]

    def nodal(ys):
        f = hull((0, *ys))
        return [sum(weights[(1-y) % p]*pow((1-y) % p, k, p)*J(f, y)
                    * inv(diff(ys, y)) for y in ys) % p for k in range(5)]+[0]

    def binary_fit(xs, V, T, subset):
        ys = tuple(xs[i] for i in subset)
        coeff = [0]*5
        for i in subset:
            for j in range(4):
                f = [1]
                for k in range(4):
                    if k != j:
                        f = [z % p for z in mul(f, V[k])]
                term = scale(mul(V[i], f), T[i][j]*inv(diff(ys, xs[i])))
                coeff = [x % p for x in add(coeff, term)]
        # Independently use an ordinary evaluation/division of the actual data,
        # wherever the guarded factors are units in this test field.
        for m, n in ((1, 0), (0, 1), (1, 1), (2, 3), (4, 7), (11, 19)):
            v = [(a*m+b*n) % p for a, b in V]
            if not all(v):
                continue
            actual = sum(v[i]*sum(T[i][j]*inv(v[j]) for j in range(4))
                         * inv(diff(ys, xs[i])) for i in subset)*prod(v)
            observed = sum(z*pow(m, 4-k, p)*pow(n, k, p)
                           for k, z in enumerate(coeff))
            assert (actual-observed) % p == 0
        return coeff

    out1, out2, out3 = [], [], []
    for physical in permutations(roots):
        a, b, c = physical[:3]
        ys = tuple((1-x) % p for x in physical[::-1])
        F = forward(a, b, c)
        x1 = det(F+[nodal(ys[:3])])
        assert x1, (p, physical, "after third")
        out1.append(x1)
        F = F[:4]
        M = [row[:4] for row in F]
        x2 = det(M)
        assert x2, (p, physical, "Cramer pivot")
        out2.append(x2)

        def basis(j):
            q = [det([r[:k]+[-s[j]]+r[k+1:] for r, s in zip(M, F)])
                 * inv(x2) % p for k in range(4)]+[int(j == 4), int(j == 5)]
            assert all(sum(x*v for x, v in zip(row, q)) % p == 0 for row in F)
            return q

        Q = (basis(4), basis(5))
        xs = ys[:4]
        V = [[weights[(1-y) % p]*ev(q[:5], (1-y) % p) % p for q in Q] for y in xs]
        T = [[J([0]+hull(t for t in xs if t != y), x)*inv(y*diff(xs, y)) % p
              for y in xs] for x in xs]
        # Cubic divided differences of the two genuine quadratic fits.
        all4 = (0, 1, 2, 3)
        T1 = [[v*y % p for v,y in zip(row,xs)] for row in T]
        b1 = binary_fit(xs, V, T, all4)
        b2 = binary_fit(xs, V, T1, all4)
        cols = [[0]*k+b for b in (b1, b2) for k in range(4)]
        x3 = det([[c[k] if k < len(c) else 0 for c in cols] for k in range(8)])
        assert x3, (p, physical, "after second: independent constant and linear head fits")
        out3.append(x3)
    assert len(unequal) == 30 and all(len(a) == 720 for a in (out1, out2, out3))
    got = tuple(prod(a) for a in (out1, out2, out3))
    assert got == expected, (p, got)
    print(f"{p}: 30 unequal centers {prod(unequal)}; "
          f"720 each (six reads/pivot/quadratic-fit Sylvester) {got}; "
          f"{det_checks} checked determinants.")


if __name__ == "__main__":
    for prime, result in EXPECTED.items():
        run(prime, result)
    print("Finite elimination and integer Bareiss agree"
          + ("; FLINT agrees independently." if fmpz_mat is not None else "."))
