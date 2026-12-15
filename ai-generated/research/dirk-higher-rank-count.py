#!/usr/bin/env python3
"""Verify only the arithmetic consequences of the higher DIRK rank thresholds."""
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions are the count check.")


def count(p, policy):
    q, v = p // 2, (p - 1) // 2
    thresholds = [3, 6]
    for k in range(3, isqrt(p) + 1):
        if policy in ("slack", "eighteen", "fourth", "first_deficient"):
            improved = (policy == "first_deficient" or (k == 3 and policy != "slack")
                        or (k == 4 and policy == "fourth"))
            shift = 3 if improved else 2
        else:
            shift = int(policy == "all" or (policy == "third" and k == 3))
        thresholds.append(2*k*k + k - shift)
    return (p+1)//2 + 1 + sum(max(0, q + 1 - d) + max(0, v + 1 - d)
                       for d in thresholds)


for p in range(12, 1025):
    q, v = p // 2, (p - 1) // 2
    paid = sum(int(q >= 2*k*k + k - 1) + int(v >= 2*k*k + k - 1)
               for k in range(4, isqrt(p) + 1))
    assert count(p, "all") - count(p, "third") == paid
assert [count(p, "all") for p in (40, 69, 70, 71, 128, 256)] == [86, 188, 192, 197, 474, 1330]
assert [count(256, case) for case in ("previous", "third", "all")] == [1320, 1322, 1330]
for p in range(12, 1025):
    q, v = p // 2, (p - 1) // 2
    paid = sum(int(q >= 2*k*k + k - 2) + int(v >= 2*k*k + k - 2)
               for k in range(3, isqrt(p) + 1))
    assert count(p, "slack") - count(p, "all") == paid
assert [count(p, "slack") for p in (38, 39, 40, 70, 128, 256)] == [81, 85, 88, 196, 480, 1340]
for p in range(12, 4097):
    assert count(p, "eighteen") - count(p, "slack") == min(2, max(0, p - 35))
assert [count(p, "eighteen") for p in (34, 35, 36, 37, 38, 39, 40, 70, 128, 256)] == [
    70, 73, 76, 80, 83, 87, 90, 198, 482, 1342
]
for p in range(12, 4097):
    assert count(p, "fourth") - count(p, "eighteen") == min(2, max(0, p - 65))
assert [count(p, "fourth") for p in (66, 67, 70, 128, 256)] == [182, 187, 200, 484, 1344]
for p in range(12, 4097):
    paid = sum(min(2, max(0, p - 2*(2*k*k + k - 3) + 1))
               for k in range(5, isqrt(p) + 1))
    assert count(p, "first_deficient") - count(p, "fourth") == paid
assert [count(p, "fourth") for p in (104, 105)] == [353, 358]
assert [count(p, "first_deficient") for p in (104, 105, 128, 256)] == [354, 360, 486, 1350]
print("PASS: shared higher-rank counts, including all first-deficient thresholds")
