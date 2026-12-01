#!/usr/bin/env python3
"""Exact fixed-quartic and terminal primitive tests in the affine pole chart."""

from fractions import Fraction
from math import prod

D = (-1, 20, -120, 300, -330, 132)
P = 479
ROOTS = (64, 163, 240, 317, 416)


def evaluate(coeffs, z):
    return sum(a * z**i for i, a in enumerate(coeffs))


def divided_difference_primitive(z):
    # J[X (D(X)-D(z))/(X-z)](z), valid at every z.
    return sum(
        Fraction(D[i], i - j + 1) * z**(i + 1)
        for i in range(1, len(D)) for j in range(i)
    )


def unit_primitive(z):
    return sum(Fraction(a, i + 2) * z**(i + 2) for i, a in enumerate(D))


def fixed_quartic(z):
    return z*z*(1914*z**4 - 4235*z**3 + 3250*z*z - 1000*z + 100)


def terminal(z):
    return z*z*(792*z**5 - 2310*z**4 + 2520*z**3 - 1260*z**2 + 280*z - 21)


def main():
    # Polynomial degrees ≤7, so eight exact samples prove these identities.
    for z in range(8):
        assert 10 * divided_difference_primitive(z) == fixed_quartic(z)
        assert 42 * unit_primitive(z) == terminal(z)
    assert unit_primitive(1) == Fraction(1, 42)
    assert len(set(ROOTS)) == 5 and 1320 * 42 % P
    assert all(evaluate(D, z) % P == 0 for z in ROOTS)
    values = [(fixed_quartic(z) % P, terminal(z) % P) for z in ROOTS]
    assert values == [(184, 135), (277, 111), (330, 404), (333, 66), (238, 159)]
    assert prod(a*b for a, b in values) % P == 287
    print("EXACT: both polynomial primitives and all five orientations, product 287 mod 479")


if __name__ == "__main__":
    main()
