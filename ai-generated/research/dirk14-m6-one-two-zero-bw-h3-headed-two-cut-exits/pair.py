#!/usr/bin/env python3
"""New true physical normalization, including zero early sum."""
from fractions import Fraction as Q
from itertools import permutations,product
from math import prod
from sys import argv
assert len(argv)==2 and argv[1] in ('fast','direct')
direct=argv[1]=='direct'
counts=[0,0,0]
for a,b in permutations((-3,-2,-1,1,2,3),2):
    xs=(0,a,b)
    for W in (-4,-3,-2,-1,1,2,3,4):
        if W in xs:
            continue
        d=tuple(prod(Q(W-y,x-y) for y in xs if y!=x) for x in xs)
        ell=tuple(Q(1,prod(x-y for y in xs if y!=x)) for x in xs)
        for k in (1,2):
            g=3-k; v=xs[k]
            val=d[0]-d[g]*ell[0]/ell[g] if direct else 1-Q(W,v)
            assert val==1-Q(W,v)==d[0]-d[g]*ell[0]/ell[g]
            counts[0]+=1
for W,l0,lg in product((-2,-1,1,2),repeat=3):
    lam=-l0-lg; nu=-W*lg; D=lam*W-nu
    k=-Q(D,nu)
    assert k==-Q(l0,lg) and D and nu
    T=Q(3)
    U=(-lam*T/nu) if direct else (k-1)*T/W
    assert lam*T+nu*U==0 and T+W*U==k*T
    for Z in (-2,0,1):
        a=-Q(lam*Z,D)
        assert lam*(Z+W*a)-nu*a==0 and Z+W*a==Q(Z,k)
    counts[1]+=1; counts[2]+=not lam
print("three-live transfers, one-live transfers, zero early sums",*counts)
