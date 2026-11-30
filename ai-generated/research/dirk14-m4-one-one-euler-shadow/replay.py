#!/usr/bin/env python3
"""Finite, exact no-resonance receipt for the Euler parameter."""
from itertools import permutations
from math import comb, isqrt

try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat = None

D = [1, -27, 225, -825, 1485, -1287, 429]
G = [0]+D
GP = [i*G[i] for i in range(1, 8)]
U = [[comb(m, j)*GP[m] for m in range(j, 7)] for j in range(7)]
PRIMES = (1237, 1361, 202751, 202987)
EXPECTED = {
    1237: (1161, 24, 848, 567, 1149, 1049),
    1361: (442, 770, 925, 34, 200, 385),
    202751: (67220, 148377, 82091, 92251, 25382, 80722),
    202987: (190013, 68734, 180049, 173291, 16943, 33967),
}
assert U[6] == [3003]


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


def run(p):
    assert p > 13 and all(p % n for n in range(2, isqrt(p)+1))

    def inv(a):
        a %= p
        assert a
        return pow(a, -1, p)

    def ev(f, x):
        ans = 0
        for z in reversed(f):
            ans = (ans*x+z) % p
        return ans

    def trim(f):
        f = [x % p for x in f]
        while f and f[-1] == 0:
            f.pop()
        return f

    def add(a, b):
        return trim(sum(f[i] for f in (a, b) if i < len(f))
                    for i in range(max(len(a), len(b))))

    def scale(a, u):
        return trim(u*z for z in a)

    def mul(a, b):
        if not a or not b:
            return []
        c = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return trim(c)

    def power(a, n):
        f = [1]
        for _ in range(n):
            f = mul(f, a)
        return f

    def rem(a, b):
        a, b = trim(a), trim(b)
        u = inv(b[-1])
        while len(a) >= len(b):
            a = add(a, [0]*(len(a)-len(b))+scale(b, -a[-1]*u))
        return a

    def gcd(a, b):
        while b:
            a, b = b, rem(a, b)
        return scale(a, inv(a[-1]))

    roots = tuple(a for a in range(p) if ev(D, a) == 0)
    assert len(roots) == 6 and {0, 1}.isdisjoint(roots)
    hull = D[-1:]
    for a in roots:
        hull = mul(hull, [-a, 1])
    assert hull == trim(D)
    products = []
    for j in range(6):
        assert len(trim(U[j])) == 7-j
        n = 6-j

        def T(x):
            v = []
            for k in range(7):
                if k != j:
                    v = add(v, scale(mul(U[k], power([x, -1], k)),
                                     (j+1)*inv(j-k)))
            return v

        t0 = T(0)
        norms = 1
        for a in roots:
            b = add(mul(power([a, -1], j), t0),
                    scale(mul(power([0, -1], j), T(a)), -1))
            assert gcd(U[j], b) == [1], (p, j, a)
            columns = [rem([0]*k+b, U[j]) for k in range(n)]
            rep = [[c[t] if t < len(c) else 0 for c in columns] for t in range(n)]
            d = bareiss(rep)
            if fmpz_mat is not None:
                assert int(fmpz_mat(rep).det()) == d
            assert d % p, (p, j, a)
            norms = norms*(d % p) % p
            # Independent scalar formula at three finite arguments, even if they
            # are not roots. This checks the anchored subtraction's coefficients.
            for xi in (0, 1, a):
                def t(x):
                    return sum((j+1)*inv(j-k)*ev(U[k], xi)*pow(x-xi, k, p)
                               for k in range(7) if k != j) % p
                assert ev(b, xi) == (pow(a-xi, j, p)*t(0)-pow(-xi, j, p)*t(a)) % p
        products.append(norms)
    print(f"{p}: 36 unit norms, product by resonance {tuple(products)}")
    return tuple(products)


if __name__ == "__main__":
    for prime in PRIMES:
        assert run(prime) == EXPECTED[prime]
    print("Polynomial Euclid and integral Bareiss agree"
          + ("; independent FLINT agrees." if fmpz_mat is not None else "."))
