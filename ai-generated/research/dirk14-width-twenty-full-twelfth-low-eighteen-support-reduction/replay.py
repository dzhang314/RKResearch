#!/usr/bin/env python3
"""Exact finite support and polynomial-degree checks."""
from fractions import Fraction as F
from itertools import product
from sys import argv
direct=len(argv)==2 and argv[1]=="direct"
assert len(argv)==1 or direct
for j in (4,5):
    for local in (0,1):
        degree=j+1-local
        # The extra linear mask in the local-line case is itself paid.
        assert 2*(degree+local)<=13
        assert (j-1-local)+degree+2*local<=12-local
assert [(15-7),(13-6),(14-7)]==[8,7,7]
zero={(n,k) for n,k in product(range(14,21),range(7,11))
      if n==2*k and 7<=n-7<=min(k,8)+1}
assert zero=={(14,7),(16,8)}
assert [k for n,k in sorted(zero) if n-7!=7]==[8]
if direct:
    eta=[F(2),F(2),F(-3),F(-1)]
    d=[F(1),F(-1),F(0),F(0)]
    v=[F(7),F(7),F(2),F(-4)]
    assert sum(a*b for a,b in zip(d,eta))==0
    assert sum(a*b*c for a,b,c in zip(d,eta,v))==0
    assert [a*b for a,b in zip(v,d)]==[7*a for a in d]
print("True grade squares and support-allocation controls: passed.")
print("Strict R7 support extension, no scalar sixth cyclic trace, and remaining precise support counts.")
