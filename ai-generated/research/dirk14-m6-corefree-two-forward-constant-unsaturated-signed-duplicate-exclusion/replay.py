#!/usr/bin/env python3
"""Independent exact guard for T_a(σ) with σ≠a at the fixed proper roots."""
from fractions import Fraction
from math import isqrt, prod

D = (1, -27, 225, -825, 1485, -1287, 429)
PRIMES = (1237, 1361, 202751, 202987)

def ev(coeffs, x, p):
    value = 0
    for c in reversed(coeffs):
        value = (x * value + c) % p
    return value

def hull(xs):
    out = [1]
    for r in xs:
        prev = out
        out = [0] * (len(prev)+1)
        for k,v in enumerate(prev):
            out[k] -= r*v
            out[k+1] += v
    return out

def coeffs_by_subsets(rs):
    from itertools import combinations
    return [(-1)**(len(rs)-j)*sum(prod(s) for s in combinations(rs,len(rs)-j))
            for j in range(len(rs)+1)]

def red(x,p):
    return x.numerator * pow(x.denominator,-1,p) % p

for p in PRIMES:
    assert all(p % d for d in range(2, isqrt(p)+1))
    roots = tuple(x for x in range(2,p) if ev(D,x,p)==0)
    assert len(roots)==6 and all(v%p for v in (D[-1],ev(D,0,p),ev(D,1,p)))
    assert [429*c%p for c in coeffs_by_subsets(roots)]==[c%p for c in D]
    diag, off = [], []
    for a in roots:
        others = tuple(r for r in roots if r!=a)
        P = coeffs_by_subsets(others)
        assert P==hull(others) and len(P)==6 and P[5]==1
        T = [0,0]+[(c*pow(j+2,-1,p))%p for j,c in enumerate(P)]
        for r in roots:
            frac = sum(Fraction(c*r**(j+2),j+2) for j,c in enumerate(P))
            value = ev(T,r,p)
            assert value==red(frac,p) and value!=0
            (diag if r==a else off).append(value)
    assert (len(diag),len(off))==(6,30)
    print(f"{p}: all 6 pivots and 30 off-a proper roots; products {prod(diag)%p} / {prod(off)%p}")
