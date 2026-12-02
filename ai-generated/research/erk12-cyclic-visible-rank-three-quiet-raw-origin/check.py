#!/usr/bin/env python3
"""Standalone fraction-only 120 primitive signs over shifted L6 boxes."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

D = 10**12
F = (33765242898, 169395306766, 380690406958,
     619309593041, 830604693233, 966234757101)
roots = tuple((Q(a,D), Q(a+1,D)) for a in F)


def shifted_legendre_numerator(a):
    return (924*a**6-2772*a**5*D+3150*a**4*D**2-1680*a**3*D**3
            +420*a**2*D**4-42*a*D**5+D**6)


def point(v):
    return Q(v), Q(v)


def plus(a,b):
    return a[0]+b[0], a[1]+b[1]


def times(a,b):
    corners = tuple(u*v for u in a for v in b)
    return min(corners), max(corners)


def hull_coefficients(subset):
    coeffs = [point(1)]
    for i in subset:
        lo, hi = roots[i]
        shifted = [point(0)] + coeffs
        scaled = [times((-hi,-lo), a) for a in coeffs] + [point(0)]
        coeffs = [plus(a,b) for a,b in zip(shifted,scaled)]
    return coeffs


def evaluate(target, coeffs):
    x = roots[target]
    v = point(0)
    for k, coef in reversed(tuple(enumerate(coeffs))):
        v = plus(times(x,v), times(point(Q(1,k+2)),coef))
    return times(times(x,x),v)


def main():
    for j, (lo,hi) in enumerate(roots):
        assert 0 < lo < hi < 1
        assert shifted_legendre_numerator(F[j])*shifted_legendre_numerator(F[j]+1) < 0
        if j:
            assert roots[j-1][1] < lo
    counts = Counter()
    best = None
    for S in combinations(range(6),3):
        coeffs = hull_coefficients(S)
        assert len(coeffs) == 4
        for j in range(6):
            lo, hi = evaluate(j, coeffs)
            if lo > 0:
                sign, gap = 1,lo
            else:
                assert hi < 0
                sign, gap = -1,-hi
            assert gap > Q(1,10**7)
            counts[j in S, sign] += 1
            rec = gap, j, S
            best = min(best, rec) if best is not None else rec
    assert counts == {(True,1):22,(True,-1):38,(False,1):27,(False,-1):33}
    assert sum(counts.values()) == 120
    print("six disjoint exact shifted-Legendre brackets verified")
    print("target in hull: 22 positive, 38 negative")
    print("target outside hull: 27 positive, 33 negative")
    print(f"all 120 certified absolute values > 1/10000000, smallest at {(best[1],best[2])}")


if __name__ == "__main__":
    main()
