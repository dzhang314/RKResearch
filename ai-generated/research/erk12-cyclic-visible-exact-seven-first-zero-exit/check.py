#!/usr/bin/env python3
"""Exact root boxes and all 90 quartic-hull primitive signs; no floats."""
from collections import Counter
from fractions import Fraction
from itertools import combinations

D = 10**12
FLOORS = (33765242898, 169395306766, 380690406958,
          619309593041, 830604693233, 966234757101)
BOXES = tuple((Fraction(a, D), Fraction(a + 1, D)) for a in FLOORS)


def legendre_numerator(a):
    return (924*a**6 - 2772*a**5*D + 3150*a**4*D**2 - 1680*a**3*D**3
            + 420*a**2*D**4 - 42*a*D**5 + D**6)


def point(x):
    q = Fraction(x)
    return q, q


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[1], -a[0]


def mul(a, b):
    values = tuple(x*y for x in a for y in b)
    return min(values), max(values)


def factor(coeff, root):
    return [add(a, b) for a, b in zip(
        [point(0)] + coeff, [mul(neg(root), a) for a in coeff] + [point(0)]
    )]


def horner(x, coefficients):
    total = point(0)
    for coef in reversed(coefficients):
        total = add(coef, mul(x, total))
    return total


def integral(target, subset):
    coefficients = [point(1)]
    for i in subset:
        coefficients = factor(coefficients, BOXES[i])
    assert len(coefficients) == 5
    steps = range(2, 7)
    assert all(60 % k == 0 for k in steps)
    normalized = [mul(point(Fraction(1, k)), a)
                  for k, a in zip(steps, coefficients)]
    legacy_normalized = [mul(point(60 // k), a)
                         for k, a in zip(steps, coefficients)]
    x = BOXES[target]
    low, high = mul(mul(x, x), horner(x, normalized))
    scaled = mul(mul(x, x), horner(x, legacy_normalized))
    assert scaled == (60*low, 60*high)
    return low, high


def main():
    assert len(BOXES) == 6
    for j, (lo, hi) in enumerate(BOXES):
        a = FLOORS[j]
        assert 0 < lo < hi < 1
        assert legendre_numerator(a) * legendre_numerator(a + 1) < 0
        if j:
            assert BOXES[j - 1][1] < lo
    print("six disjoint exact Legendre brackets, all endpoint signs opposite")

    signs = Counter()
    gaps = {}
    hulls = tuple(combinations(range(6), 4))
    assert len(hulls) == 15
    for j in range(6):
        for subset in hulls:
            included = j in subset
            lo, hi = integral(j, subset)
            sign = 1 if lo > 0 else -1 if hi < 0 else 0
            assert sign != 0, (j, subset, lo, hi)
            signs[included, sign] += 1
            gap = lo if sign > 0 else -hi
            record = gap, j, subset
            gaps[included] = min(gaps.get(included, record), record)
    assert signs == {(True, 1): 34, (True, -1): 26,
                     (False, 1): 18, (False, -1): 12}
    assert sum(signs.values()) == 90
    for included, threshold in ((True, Fraction(2, 10**7)),
                                (False, Fraction(1, 10**5))):
        gap, j, subset = gaps[included]
        assert threshold < gap
        print(f"target {'in' if included else 'outside'} hull: "
              f"{signs[included, 1]} positive, {signs[included, -1]} negative; "
              f"certified absolute lower bound > {threshold}")
        print(f"  smallest enclosure bound at zero-based {(j, subset)}: {gap}")
    print("all 90 intervals equal existing primitive60 intervals divided by 60")


if __name__ == "__main__":
    main()
