#!/usr/bin/env python3
"""Fixed-root guards for the half-clock binary branch; no tableau data."""
from itertools import permutations
from math import isqrt, prod


def d(x):
    return 132*x**5 - 330*x**4 + 300*x**3 - 120*x**2 + 20*x - 1


for prime, expected in (
    (479, (48, 402, 244, 76, 451)),
    (1373, (639, 1125, 358, 466, 245)),
):
    assert all(prime % q for q in range(2, isqrt(prime) + 1))
    assert 264 % prime
    roots = [u for u in range(prime) if d(u) % prime == 0]
    assert len(roots) == 5 and 0 not in roots and 1 not in roots
    ledger = [1]*5
    for a, b in permutations(roots, 2):
        t = a*pow(2, -1, prime) % prime
        complement = [u for u in roots if u not in (a, b)]

        def p(x):
            return prod(x-u for u in complement) % prime

        def h(x):
            return (4*t**3*p(x) + p(a)*x*x*(2*t-x)) % prime

        terms = (d(t), p(a)+4*p(t), h(b), h(1), 4*t**3-p(a))
        assert all(v % prime for v in terms), (prime, a, b, terms)
        ledger = [x*y % prime for x, y in zip(ledger, terms)]
    assert tuple(ledger) == expected
    print(f"EXACT {prime}: 20 fixed orientations × 5 guards; products {tuple(ledger)}")
