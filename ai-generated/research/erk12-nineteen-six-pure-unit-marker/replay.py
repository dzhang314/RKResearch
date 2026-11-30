#!/usr/bin/env python3
"""Exact fixed omitted-Lobatto-cardinal primitive at numerical unit."""
from math import isqrt, prod

p = 181
d = [132, -330, 300, -120, 20, -1]  # descending
roots = [52, 81, 91, 101, 130]
assert all(p % j for j in range(2, isqrt(p) + 1))
assert len(set(roots)) == 5
assert 132 % p and all(0 < r < p and r != 1 for r in roots)
assert all(k % p for k in range(2, 7))


def horner(coefs, x):
    v = 0
    for a in coefs:
        v = (a + x * v) % p
    return v


primitives = []
for t in roots:
    quot = [d[0] % p]
    for a in d[1:-1]:
        quot.append((a + t * quot[-1]) % p)
    assert (d[-1] + t * quot[-1]) % p == 0
    assert horner(d, t) == 0 and horner(quot, t) != 0
    # The physical test is the anchored cardinal X D(X)/(X-t).
    integral = sum(a * pow(6 - j, -1, p) for j, a in enumerate(quot)) % p
    assert integral != 0
    primitives.append(integral)

assert primitives == [118, 133, 145, 34, 114]
print(f"unit primitives: {primitives}; product {prod(primitives) % p} mod {p}")
