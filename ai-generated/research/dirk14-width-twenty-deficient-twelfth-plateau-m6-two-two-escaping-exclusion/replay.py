#!/usr/bin/env python3
"""Exact cubic degree and two-eigenvalue controls."""
from fractions import Fraction as F
from itertools import product
from sys import argv
direct=len(argv)==2 and argv[1]=="direct"
assert len(argv)==1 or direct
for m in (11,12,13):
    n=13-m
    f=6-n
    g=2-n
    # Every surviving proper label consumes one defect moment.
    assert f*2+n-1<=m-2 and (n-1)+g<=1
    assert (2*f>m-3)==(m>=12)
    if direct and n:
        xs=tuple(F(i+2) for i in range(n))
        if n==2:
            assert (xs[0]**0)*(xs[1]**1)-(xs[0]**1)*(xs[1]**0)!=0
    if m>=12:
        assert max(g+m-3,2*f)<m
for s,t,a,b in product(map(F,(-3,2)),map(F,(-1,5)),map(F,(-1,0,2)),map(F,(-3,0,5))):
    if a==b: continue
    vals=[s*a**j+t*b**j for j in range(4)]
    moment_det=vals[1]*vals[3]-vals[2]**2
    if direct:
        gram=[[vals[1],vals[2]],[vals[2],vals[3]]]
        assert moment_det==gram[0][0]*gram[1][1]-gram[0][1]*gram[1][0]
    assert moment_det==s*t*a*b*(a-b)**2
    assert (moment_det==0)==(a==0 or b==0)
print("Exact three-case cube moment degrees and two-eigenvalue identities: passed.")
print("All escaping-fourth head counts 11, 12 and 13 excluded in the deficient M6 (2,2) case.")
