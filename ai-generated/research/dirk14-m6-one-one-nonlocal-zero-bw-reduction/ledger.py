#!/usr/bin/env python3
"""Fixed reverse prefix primitives and forward first-proper obstruction."""
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod
from sys import argv

assert len(argv) == 2 and argv[1] in ("fast", "direct")
direct = argv[1] == "direct"
D = (1, -27, 225, -825, 1485, -1287, 429)


def evaluate(f, t, p):
    a = 0
    for c in reversed(f):
        a = (c + t * a) % p
    return a


def hull(roots, p):
    acc = [1]
    for r in roots:
        out = [0] * (len(acc) + 1)
        for i, c in enumerate(acc):
            out[i] -= r * c
            out[i + 1] += c
        acc = [t % p for t in out]
    return acc


def primitive(roots, target, shift, p):
    if direct:
        n = len(roots)
        co = [(-1) ** (n - i) * sum(prod(c) for c in combinations(roots, n - i))
              for i in range(n + 1)]
        z = sum(Fraction(c * target ** (i + shift + 1), i + shift + 1)
                for i, c in enumerate(co))
        return z.numerator * pow(z.denominator, -1, p) % p
    return sum(c * pow(target, i + shift + 1, p) * pow(i + shift + 1, -1, p)
               for i, c in enumerate(hull(roots, p))) % p


for p in (1237, 1361, 202751, 202987):
    assert 429 % p and p > 17 and all(p % d for d in range(2, isqrt(p) + 1))
    proper = tuple(t for t in range(p) if evaluate(D, t, p) == 0)
    assert len(proper) == 6 and 0 not in proper and 1 not in proper
    assert {1 - t if t <= 1 else p + 1 - t for t in proper} == set(proper)
    assert [429 * a % p for a in hull(proper, p)] == [a % p for a in D]
    nodes = proper + (1,)
    reverse = [
        [primitive((a,) + rest, a, 1, p) for a in nodes
         for rest in combinations(tuple(t for t in nodes if t != a), n - 1)]
        for n in range(1, 6)
    ]
    for n, terms in enumerate(reverse, 1):
        assert len(terms) == 7 * len(list(combinations(range(6), n - 1)))
    forward = [primitive((a,) + tuple(r for r in proper if r not in (a, theta)), a, 1, p)
               for a in proper for theta in proper if theta != a]
    assert len(forward) == 30 and all(forward)
    if p != 1361:
        assert all(all(row) for row in reverse)
    else:
        assert [row.count(0) for row in reverse] == [0, 0, 1, 0, 0]
    print(p, "reverse [count,zero_count,product]", [
        (len(row), row.count(0), prod(row) % p) for row in reverse
    ], "forward", (len(forward), prod(forward) % p))
