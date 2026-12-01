"""Exact rational intervals for the fixed shifted-L6 omitted primitives."""
from fractions import Fraction
from itertools import combinations
from math import comb

D = 10**12
floor = (33765242898, 169395306766, 380690406958,
         619309593041, 830604693233, 966234757101)
roots = tuple((Fraction(a, D), Fraction(a+1, D)) for a in floor)
coeff = tuple((-1)**k * comb(6, k) * comb(6+k, k) for k in range(7))

def evaluate(p, x):
    v = 0
    for a in reversed(p):
        v = a + x*v
    return v

def add(x, y):
    return (x[0]+y[0], x[1]+y[1])

def mul(x, y):
    corner = [a*b for a in x for b in y]
    return (min(corner), max(corner))

def neg(x):
    return (-x[1], -x[0])

def product(rs):
    z = (Fraction(0),)*2
    p = [(Fraction(1),)*2]
    for a in rs:
        old = [mul(neg(a), z_i) for z_i in p]
        p = [add(u, v) for u, v in zip([z]+p, old+[z])]
    return p

def horner(p, x):
    v = (Fraction(0),)*2
    for a in reversed(p):
        v = add(a, mul(x, v))
    return v

assert coeff == (1,-42,420,-1680,3150,-2772,924)
assert all(0 < a < b < 1 for a, b in roots)
assert all(a[1] < b[0] for a, b in zip(roots, roots[1:]))
margin = Fraction(1, 100000)
expect = [(16,15),(15,16),(16,15),(16,15),(18,13),(24,7)]
rep = []
for j,x in enumerate(roots):
    a,b = (evaluate(coeff,u) for u in x)
    assert (a>0,b>0) == (j % 2 == 0, j % 2 == 1)
    positive, negative = 0,0
    for k in range(5):
        for S in combinations([i for i in range(6) if i != j], k):
            poly = product([roots[i] for i in S])
            pv = [mul(y, (Fraction(1,m+2),)*2) for m,y in enumerate(poly)]
            p_lo, p_hi = mul(mul(x,x), horner(pv,x))
            assert p_lo>margin or p_hi< -margin, (j, S, p_lo, p_hi)
            positive += p_lo>margin
            negative += p_hi< -margin
    rep.append((positive,negative))
assert rep == expect and sum(sum(x) for x in rep)==186
print("Six ordered rational root brackets; 186 strict real enclosures.")
print("Positive/negative per omitted root:", rep)
print("Every omitted primitive has magnitude greater than 1/100000.")
