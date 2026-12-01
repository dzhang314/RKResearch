#!/usr/bin/env python3
"""Exact reflected origin-factor checks for the affine regular cubic."""

from itertools import combinations
from math import prod

MOD = 479
ROOTS = (64, 163, 240, 317, 416)


def jacobi(x):
    return 132*x**5 - 330*x**4 + 300*x**3 - 120*x*x + 20*x - 1


def cleared_primitive(a, b, y):
    u, v = (1-a)*(1-b), a+b-2
    return 30*u*y*y + 20*(v-u)*y**3 + 15*(1-v)*y**4 - 12*y**5


def main():
    assert 132 * 60 % MOD
    assert len(set(ROOTS)) == 5 and all(jacobi(x) % MOD == 0 for x in ROOTS)
    values = [
        cleared_primitive(a, b, x) % MOD
        for a, b in combinations(ROOTS, 2) for x in ROOTS
        if (x+a-1) % MOD != 0 and (x+b-1) % MOD != 0
    ]
    assert len(values) == 30
    assert 0 not in values and prod(values) % MOD == 354
    print("EXACT: 30 reflected origin-cubic orientations, product 354 mod 479")


if __name__ == "__main__":
    main()
