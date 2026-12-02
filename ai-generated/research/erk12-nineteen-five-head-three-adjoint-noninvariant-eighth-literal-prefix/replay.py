"""Exact split-prime quartic primitive test on ordered fixed choices."""

from itertools import permutations
from math import isqrt, prod


def d(x):
    return ((((132 * x - 330) * x + 300) * x - 120) * x + 20) * x - 1


def run(p, expected):
    assert all(p % n for n in range(2, isqrt(p) + 1)) and 132 % p
    roots = [x for x in range(p) if d(x) % p == 0]
    assert len(roots) == 5 and 0 not in roots and 1 not in roots
    assert all(d(1 - x) % p == 0 for x in roots)
    tuples = [(a, u, w) for u, w in permutations(roots, 2)
              for a in [1, *roots] if a != u]
    assert len(tuples) == 100
    den = [2 * (u - 2 * a) % p for a, u, w in tuples]
    num = [(a * (3 * u - 5 * a) - 2 * w * (u - 2 * a)) % p
           for a, u, w in tuples]
    assert all(den) and all(num)
    out = (prod(den) % p, prod(num) % p)
    assert out == expected
    print(f"EXACT: {p}, all {len(tuples)} ordered fixed choices, products {out}")


run(479, (403, 61))
run(491, (181, 461))
