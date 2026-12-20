"""Exact rational-polynomial replay of the DIRK14 mirrored clock exclusion."""
from itertools import permutations, product

import sympy as sp

x, a = sp.symbols("x a")
center = sp.Rational(1, 2)
d6 = sp.jacobi(6, 1, 1, 2 * x - 1)
p = x * (x - a)


def primitive(f):
    return sum(c * x ** (k + 1) / (k + 1) for (k,), c in sp.Poly(f, x).terms())


def integral(f):
    return sum(c / (k + 1) for (k,), c in sp.Poly(f, x).terms())


def trace(f):
    j = primitive(f)
    return sp.expand(center * d6.subs(x, center) * j.subs(x, a)
                     - a * d6.subs(x, a) * j.subs(x, center))


def det(rows):
    result = sp.Poly(0, a, domain=sp.QQ)
    for perm in permutations(range(4)):
        parity = sum(perm[i] > perm[j] for i in range(4) for j in range(i + 1, 4))
        term = (-1) ** parity
        for i, j in enumerate(perm):
            term *= rows[i][j]
        result += term
    return result


def check():
    raw = [trace(p**2 * x**j) for j in range(3)]
    common = a * (2 * a - 1)
    v = [sp.Poly(t, a, domain=sp.QQ).exquo(sp.Poly(common, a)).as_expr()
         for t in raw]
    assert sp.Poly(sp.gcd_list(v), a).degree() == 0
    for k in range(3):
        f = [sp.expand(p**2 * (v[k] * x**j - v[j] * x**k))
             for j in range(3) if j != k]
        g = [sp.expand(z.subs(x, 1 - x)) for z in f]
        df, dg = ([sp.diff(z, x) for z in u] for u in (f, g))
        jf = [primitive(z) for z in f]

        def row(left, right, m):
            return [sp.Poly(integral(u * w * (x - center)**m), a, domain=sp.QQ)
                    for u, w in product(left, right)]

        rows = [row(f, g, 0), row(f, g, 1), row(jf, g, 0),
                row(df, dg, 1), row(df, dg, 2), row(f, dg, 2)]
        minors = [det([rows[i] for i in ind])
                  for ind in [(0, 1, 2, 4), (0, 1, 2, 5), (0, 2, 3, 4)]]
        gcd = sp.gcd(sp.gcd(minors[0], minors[1]), minors[2]).monic()
        assert gcd == sp.Poly(v[k]**4, a, domain=sp.QQ).monic()
        print(f"trace coordinate {k}: verified three minors (gcd degree {gcd.degree()})")


if __name__ == "__main__":
    check()
