#!/usr/bin/env python3
"""Verify only the arithmetic consequences of the higher DIRK rank thresholds."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions are the count check.")


def count(p, policy):
    q, v = p // 2, (p - 1) // 2
    thresholds = [3, 6]
    for k in range(3, isqrt(p) + 1):
        shift = policy == "all" or (policy == "third" and k == 3)
        thresholds.append(2*k*k + k - int(shift))
    return q + 1 + sum(max(0, q + 1 - d) + max(0, v + 1 - d)
                       for d in thresholds)


for p in range(12, 1025):
    q, v = p // 2, (p - 1) // 2
    paid = sum(int(q >= 2*k*k + k - 1) + int(v >= 2*k*k + k - 1)
               for k in range(4, isqrt(p) + 1))
    assert count(p, "all") - count(p, "third") == paid
assert [count(p, "all") for p in (40, 69, 70, 71, 128, 256)] == [86, 187, 192, 196, 474, 1330]
assert [count(256, case) for case in ("previous", "third", "all")] == [1320, 1322, 1330]
print("PASS: shared higher-rank counts")
