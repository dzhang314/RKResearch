#!/usr/bin/env python3
"""Exact scalar checks for the two-zero-diagonal DIRK14 terminal cut.

Polynomials are tuples of rational coefficients, lowest degree first.
No numerical solves, external packages, or access to a tableau are needed.
"""
from fractions import Fraction as F
from math import comb, gcd, lcm

Gstar = (F(1), F(-3), F(45, 13), F(-25, 13), F(75, 143), F(-9, 143), F(1, 429))
for j in range(6):
    # G(x) = sum_i Gstar[i] x^(7-i). These are the weighted equations.
    assert sum(g / ((8-i+j)*(9-i+j)) for i, g in enumerate(Gstar)) == 0
assert sum(g / (8-i) for i, g in enumerate(Gstar)) != 0


def primitive(poly):
    """Clear denominators and content, normalizing the leading sign."""
    den = lcm(*(c.denominator for c in poly))
    ints = [int(c*den) for c in poly]
    while ints and ints[-1] == 0:
        ints.pop()
    if not ints:
        return ()
    unit = gcd(*ints) * (1 if ints[-1] > 0 else -1)
    return tuple(c // unit for c in ints)


def remainder(f, g):
    """Polynomial Euclidean remainder over Q, up to a nonzero scalar."""
    p = list(map(F, f))
    while len(p) >= len(g):
        q = p[-1] / g[-1]
        for i, c in enumerate(reversed(g)):
            p[-i-1] -= q*c
        while p and p[-1] == 0:
            p.pop()
    return primitive(p)


def coefficient(m, k):
    # Coefficient of z^k in G*(z)/(1-y*z)^(m+4), as a polynomial in y.
    return primitive([Gstar[k-i] * comb(m+3+i, i) for i in range(k+1)])


expected = {
    1: ((-5, 45, -117, 91), (15, -275, 1485, -3003, 2002),
        (10, -55, 66), (-2, 5), (1,)),
    2: ((15, -78, 91), (-25, 270, -819, 728), (-5, 12), (1,)),
}
for m, rows in expected.items():
    N = 6-m
    first, second = coefficient(m, N-2), coefficient(m, N-1)
    seq = [first, second]
    f, g = second, first
    while g:
        f, g = g, remainder(f, g)
        if g:
            seq.append(g)
    assert tuple(seq) == rows and f == (1,)
    print(f"m={m}: coefficients, then primitive Euclidean remainders: {seq}")
print("PASS: six terminal moments, nonzero integral, both polynomial gcds equal 1.")
