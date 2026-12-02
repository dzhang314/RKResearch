"""Exact split-prime reality-independent guards for the third-repeat gate."""

from itertools import permutations
from math import isqrt, prod


def d(x):
    return ((((132 * x - 330) * x + 300) * x - 120) * x + 20) * x - 1


def check(p, expected):
    assert all(p % n for n in range(2, isqrt(p) + 1)) and 132 % p
    roots = [x for x in range(p) if d(x) % p == 0]
    assert len(roots) == 5 and 0 not in roots and 1 not in roots
    assert all(d(1 - x) % p == 0 for x in roots)
    out = []
    for u, v, w in permutations(roots, 3):
        def g(a):
            return (w * v**2 * (15 * v**2 - 20 * (a + u) * v + 30 * a * u)
                    - v**3 * (12 * v**2 - 15 * (a + u) * v + 20 * a * u)) % p

        den = (g(1) - g(0)) % p
        assert den
        a = -g(0) * pow(den, -1, p) % p
        assert g(a) == 0
        guards = ((3 * v**2 - 4 * (u + w) * v + 6 * w * u) % p,
                  den, a * (a - 1) * d(a) % p,
                  (3 * v**2 - 4 * (a + u) * v + 6 * a * u) % p)
        assert all(guards)
        out.append(guards)
    assert len(out) == 60
    result = tuple(prod(values) % p for values in zip(*out))
    assert result == expected
    print(f"EXACT: {p}, all {len(out)} ordered distinct fixed triples, products {result}")


check(181, (43, 43, 100, 179))
check(479, (66, 70, 150, 392))
