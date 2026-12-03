#!/usr/bin/env python3
"""Exact closed rational interval replay of all 168 Jacobi stops."""
from fractions import Fraction as F
from itertools import combinations

COEFF = tuple(map(F, (-8, 280, -3080, 15400, -40040, 56056, -40040, 11440)))
for j in range(7):
    assert sum(COEFF[i] / ((i + j + 2) * (i + j + 3)) for i in range(8)) == 0

def evaluate(coeff, a):
    v = F(0)
    for c in reversed(coeff):
        v = v * a + c
    return v

D = 10**15
floors = (50121002294269, 161406860244631, 318441268086910,
          681558731913089, 838593139755368, 949878997705730)
small = tuple((F(k, D), F(k + 1, D)) for k in floors)
for a, b in small:
    assert 0 < a < b < 1
    assert evaluate(COEFF, a) * evaluate(COEFF, b) < 0
middle = F(1, 2)
assert evaluate(COEFF, middle) == 0
sites = (*small[:3], (middle, middle), *small[3:], (F(1), F(1)))
assert len(sites) == 8
assert all(sites[i][1] < sites[i + 1][0] for i in range(7))
assert evaluate(COEFF, F(1)) != 0
print("7 exact beta moments; 6 disjoint sign boxes + midpoint = all 7 Jacobi roots")
print("fixed endpoint 1 distinct; exactly 8 candidate reflected clocks")

def add(a, b):
    return a[0] + b[0], a[1] + b[1]

def mul(a, b):
    p = tuple(x*y for x in a for y in b)
    return min(p), max(p)

def neg(a):
    return -a[1], -a[0]

ZERO = (F(0), F(0))
ONE = (F(1), F(1))
positive = negative = 0
lower = F(9, 10**7)
for subset in combinations(range(8), 5):
    coefficients = [ONE]
    for k in subset:
        coefficients = [add(mul(u, neg(sites[k])), v)
                        for u, v in zip(coefficients + [ZERO], [ZERO] + coefficients)]
    for a in range(8):
        if a in subset:
            continue
        value = ZERO
        for j in range(5, -1, -1):
            value = add(mul(value, sites[a]),
                        tuple(c / (j + 2) for c in coefficients[j]))
        value = mul(value, mul(sites[a], sites[a]))
        if value[0] > lower:
            positive += 1
        else:
            assert value[1] < -lower, (subset, a, value)
            negative += 1
assert (positive, negative) == (78, 90)
print("168 exact stopped tests: 78 positive and 90 negative")
print("every modulus strictly exceeds 9/10000000 for monic Q")
