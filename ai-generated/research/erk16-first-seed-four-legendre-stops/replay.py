#!/usr/bin/env python3
"""Exact degree-four stopped Legendre gate in every paid characteristic."""
from math import gcd

import sympy as sp


def main():
    a, b, t, x = sp.symbols("a b t x")

    def shifted(n, z):
        return sp.expand(sp.legendre(n, 2 * z - 1))

    def primitive(f, endpoint):
        return sp.integrate(f, (x, 0, endpoint))

    l3, l4, l8 = (shifted(n, x) for n in (3, 4, 8))
    for n, poly in ((3, l3), (4, l4), (8, l8)):
        assert all(primitive(poly * x**k, 1) == 0 for k in range(n))
    assert l8.subs(x, 0) == l8.subs(x, 1) == 1
    assert [sp.Poly(p, x).LC() for p in (l3, l4, l8)] == [20, 70, 12870]

    delta = 10 * t**2 - 15 * t + 6
    rows = sp.Matrix([[primitive(x**k * (x - 1) * p, t)
                       for p in (l3, l4)] for k in (0, 1)])
    assert sp.expand(rows.det() - t**4 * (t - 1)**6 * delta / 9) == 0
    a3 = 3 * (8 * t**2 - 9 * t + 2)
    a4 = 70 * t**3 - 112 * t**2 + 51 * t - 6
    assert all(sp.expand(rows[0, j] - t * (t - 1)**2 * p / 6) == 0
               for j, p in enumerate((a3, a4)))
    assert sp.resultant(delta, a3, t) == 576

    def reduce_delta(f):
        return sp.rem(f, delta, t)

    leading_inverse = sp.invert(70 * a3, delta, t)
    assert leading_inverse == sp.Rational(17, 1344) - sp.Rational(5, 224) * t
    assert reduce_delta(leading_inverse * 70 * a3) == 1
    numerator = sp.Poly(a3 * l4 - a4 * l3, x)
    q = [reduce_delta(numerator.nth(i) * leading_inverse) for i in range(4)]
    expected = [
        t / 14 - sp.Rational(1, 35),
        sp.Rational(8, 35) - 6 * t / 7,
        15 * t / 7,
        -(10 * t + 8) / 7,
    ]
    assert q == expected

    # The successive U^k remainders modulo the monic quartic.
    powers = [[1, 0, 0, 0]]
    for _ in range(8):
        old = powers[-1]
        powers.append([
            reduce_delta((old[j - 1] if j else 0) - old[-1] * q[j])
            for j in range(4)
        ])
    full = sp.Poly(l8, x)
    remainder = sp.Poly(sum(full.nth(k) * a**k * powers[k][0] for k in range(9)), a, t)
    den, integer_remainder = remainder.clear_denoms(convert=True)
    assert den == 168070 == 2 * 5 * 7**5
    assert integer_remainder.degree(a) == 8 and integer_remainder.degree(t) == 1

    pair = sp.resultant(shifted(8, b), 10 * b**2 - 15 * a * b + 6 * a**2, b)
    u0 = int(sp.resultant(shifted(8, a), pair, a))
    constant = sp.resultant(delta, integer_remainder.as_expr(), t)
    u1 = int(sp.resultant(shifted(8, a), constant, a))
    assert u0 != 0 and u1 != 0
    assert (len(str(abs(u0))), len(str(abs(u1)))) == (130, 158)
    assert gcd(abs(u0), abs(u1)) == 2**16 * 3**24 * 5**8 * 11**12 * 13**8

    print("shifted Legendre moments and the five-row determinant checked")
    print("constant-remainder denominator:", den)
    print("two integer resultant lengths: 130, 158")
    print("gcd: 2^16 * 3^24 * 5^8 * 11^12 * 13^8 (entirely paid)")


if __name__ == "__main__":
    main()
