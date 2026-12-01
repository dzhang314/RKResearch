#!/usr/bin/env python3
"""Guarded mask response identities before the literal first head."""
from fractions import Fraction as Q
from itertools import product
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
seen=0
for a,b in product(map(Q,(-3,-1,1,2,4)),repeat=2):
    for u,v in product(map(Q,(-2,0,1,3)),repeat=2):
        m1=a*u+b*v
        m2=a*a*u+b*b*v
        if a!=b:
            D=b*a*a-a*b*b
            assert D
            if direct:
                ustar=(b*m2-b*b*m1)/D
                vstar=(a*a*m1-a*m2)/D
            else:
                ustar=(m2-b*m1)/(a*(a-b))
                vstar=(m2-a*m1)/(b*(b-a))
            assert (ustar,vstar)==(u,v)
        if m1==m2==0:
            assert a*a*a*u+b*b*b*v==0
            if a==b:
                assert (u+v)*a**3/6==0
        seen+=1
print("Two-clock exact headless prefix moment identities",seen)
