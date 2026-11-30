#!/usr/bin/env python3
"""Exact companion to the native mixed beta contacts, not a Lean receipt."""

from math import factorial
import sympy as s

z, v = s.symbols("z v")
b0, b1, b2 = s.symbols("b0 b1 b2")
H = (1, -2, s.Rational(1, 2))


def advance(f):
    return tuple(
        (f[i - 1] / s.Integer(i) if i else 0) - (f[i] if i < len(f) else 0)
        for i in range(len(f) + 1)
    )


def beta(f, g, k=0):
    return s.expand(sum(
        fi * gj * z ** (i + j)
        * s.Rational(factorial(i + k) * factorial(j), factorial(i + j + k + 1))
        for i, fi in enumerate(f) for j, gj in enumerate(g)
    ))


def mixed_reads(k):
    return beta(H, advance(k)), beta(H, advance(k), 1), beta(advance(H), k, 1)


def main():
    # If T, L, M are all zero, this coefficient matrix kills the rear quadratic.
    G = (b0, b1, b2)
    matrix = s.Matrix([[s.diff(f, c) for c in G] for f in mixed_reads(G)])
    D = z**6 - 30*z**5 + 390*z**4 - 2760*z**3 + 11160*z**2 - 25200*z + 25200
    assert s.expand(108864000 * matrix.det() + z**4 * D) == 0

    # The actual arithmetic reverse polynomial cannot be identically zero.
    K = (v**2 * (v - 1), -v * (v - 2) * (2*v - 1), (v - 2) * (v - 1)**2 / 2)
    assert s.gcd_list(K) == 1
    T, L, _ = mixed_reads(K)
    assert s.degree(T, v) == s.degree(L, v) == 3

    # At an exact finite common root in v the full formal Sylvester
    # determinant vanishes, even if a leading coefficient specializes to 0.
    R = s.resultant(T, L, v)
    assert s.degree(R, z) == 26
    assert s.rem(R, D, z) == s.expand(
        -s.Rational(152677393, 177811200)*z**5
        -s.Rational(1083989, 109760)*z**4
        +s.Rational(461448947, 1481760)*z**3
        -s.Rational(1611627907, 740880)*z**2
        +s.Rational(10934165, 1568)*z
        -s.Rational(4040488, 441)
    )
    a, b, g = s.gcdex(R, D, z)
    assert g == 1
    assert s.expand(a * R + b * D - 1) == 0
    print("mixed center: det = -z^4 D/108864000; full degree-26 resultant coprime to D")


if __name__ == "__main__":
    main()
