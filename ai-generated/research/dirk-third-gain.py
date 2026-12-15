#!/usr/bin/env python3
"""Check the grade-count substitution only, not the rank argument."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions are the certificate.")


def count(p, d3):
    grades = [3, 6, d3] + [2*k*k+k for k in range(4, isqrt(p)+1)]
    return (p+1)//2 + 1 + sum(p+1-2*d for d in grades if d <= p//2)


for p in range(12, 1025):
    q = p//2
    v = p-1-q
    gain = (q >= 20) + (v >= 20)
    assert count(p, 20) - count(p, 21) == gain == min(2, max(0, p-39))

assert [count(p, 20) for p in range(38, 43)] == [80, 83, 86, 90, 93]
assert count(256, 21) == 1320
assert count(256, 20) == 1322
print("PASS: balanced third-threshold stage counts")
