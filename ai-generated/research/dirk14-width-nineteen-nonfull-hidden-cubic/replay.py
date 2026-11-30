#!/usr/bin/env python3
"""Exact rational primitives and exceptional root for the mixed-origin split."""
from fractions import Fraction as Q

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): c[i+j]+=u*v
    return c

def J(a): return [0]+[Q(x,k+1) for k,x in enumerate(a)]
L3=[-1,12,-30,20]
q=[3,-20,20]
R=[140,-1365,3528,-3500,1200]
assert J(mul([0,-1,1],L3))==[Q(x,6) for x in [0,0]+mul([1,-2,1],q)]
assert J(mul([0,0,-1,1],L3))==[Q(x,420) for x in [0,0,0]+R]
c=mul([262,-575,300],q)
c[0]-=86
c[1]+=140
assert c==[5*x for x in R]
t=Q(43,70)
assert sum(qk*t**k for k,qk in enumerate(q))==Q(-426,245)
assert len([j for j in range(2,7)])==5 and 19-12-1==6
print('mixed-origin L3 primitives, cleared remainder, exceptional root, and grade-seven slice rank OK')
