"""Exact split-prime receipt for the repeat-of-fourth scalar restriction."""

from itertools import permutations
from math import isqrt, prod


def d(x):
    return (((((132 * x - 330) * x + 300) * x - 120) * x + 20) * x - 1)


def check(p, expected):
    assert p > 2 and all(p % n for n in range(2, isqrt(p) + 1))
    assert 132 % p
    roots = [x for x in range(p) if d(x) % p == 0]
    assert len(roots) == len(set(roots)) == 5 and 0 not in roots and 1 not in roots
    assert all(d(1 - x) % p == 0 for x in roots)
    pairs = list(permutations(roots, 2))
    assert len(pairs) == 20
    denominators = []
    guards = []
    for u, w in pairs:
        den = 2 * (3 * u - 2 * w) % p
        assert den
        a = w * (4 * u - 3 * w) * pow(den, -1, p) % p
        assert (3 * w * w - 4 * (a + u) * w + 6 * a * u) % p == 0
        guard = a * (a - 1) * d(a) % p
        assert guard
        denominators.append(den)
        guards.append(guard)
    result = (prod(denominators) % p, prod(guards) % p)
    assert result == expected
    print(f"EXACT: {p}, all {len(pairs)} ordered distinct fixed pairs, products {result}")


check(113, (54, 93))
check(491, (303, 430))
