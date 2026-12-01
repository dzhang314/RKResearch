#!/usr/bin/env python3
"""Exact graph-free degree and Lagrange ledger for the original proper-clean profile."""
from fractions import Fraction
from itertools import product
from math import prod
from sys import argv

assert len(argv) == 2 and argv[1] in ("fast", "direct")
direct = argv[1] == "direct"
count = 0
for j in (1, 2, 3):
    n = 6-j
    for h in range(j):
        m = 14-h
        for absent, p in product(range(j-h), range(4-j)):
            U = j-h-1
            compare = m-j+1
            assert max(p+m-9, n+m-12) <= m-6-j < compare
            assert m-9-n == U
            C = m+n+absent-15
            assert U+2*p+absent <= C < compare
            count += 1
assert count == 15
print("original head/missing/subtraction degree cases",count)
for j, p in ((1,0),(1,1),(1,2),(2,0),(2,1),(3,0)):
    m, n = 15-j, 6-j
    A = 3+2*n
    square_moments = 13-8
    assert square_moments == 5
    if j == 1 and p == 0: assert A == m-1
    if j == 1 and p: assert max(A,m+p-1)-p <= m-1 and max(A,p+m-3)==m-1
    if j == 2 and p == 0: assert A == m-2
    if j == 2 and p: assert A+1-p < m-1 and A < m-1
    if j == 3: assert A+1 < m-1
print("actual q L^3 w^2 degree alternatives",6)
data=[]
for m in (12,13,14):
    xs = tuple(Fraction(i*i + 2*i - 7, 2+i%3) for i in range(m))
    assert len(set(xs))==m
    theta = Fraction(-8,5)
    d = [prod(x-y for y in xs if y!=x) for x in xs]
    Ktheta = prod(theta-x for x in xs)
    if direct:
        cols=[[Fraction(1)] for _ in xs]
        for i,x in enumerate(xs):
            for y in xs:
                if y == x: continue
                prev=cols[i]
                nxt=[Fraction(0)]*(len(prev)+1)
                for k,a in enumerate(prev):
                    nxt[k] -= y*a/(x-y)
                    nxt[k+1] += a/(x-y)
                cols[i]=nxt
        assert [c[-1] for c in cols]==[1/t for t in d]
        def interp_top(vs):
            return sum(c[-1]*v for c,v in zip(cols,vs))
    else:
        def interp_top(vs):
            return sum(v/t for v,t in zip(vs,d))
    for power in range(m):
        assert interp_top([x**power for x in xs])==int(power==m-1)
    for e in (0,1):
        assert interp_top([x**e/(x-theta) for x in xs])==-theta**e/Ktheta
    excluded=3
    A=[(2*x+7)**3 * (x**3-1)**2 for x in xs]
    assert interp_top(A)==0
    B=A[:]; B[excluded]=0
    omitted=interp_top(B)
    assert omitted==-A[excluded]/d[excluded] and omitted
    data.append((m, str(Ktheta), str(omitted)))
print("exact independent leading interpolation, simple residue and omitted support", len(data))
