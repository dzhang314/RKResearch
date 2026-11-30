#!/usr/bin/env python3
"""Exact-rational integral and determinant parity for the two true cuts."""
from fractions import Fraction as F

def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return a
def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return trim(c)
def add(a,b):
    c=[F(0)]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,x in enumerate(b):c[i]+=x
    return trim(c)
def J(p):return [0]+[F(x,i+1) for i,x in enumerate(p)]
def pw(p,k):
    v=[1]
    for _ in range(k):v=mul(v,p)
    return v
L3=[-1,12,-30,20]
L4=[1,-20,90,-140,70]
for p in (L3,L4):
    assert all(sum(F(x,i+k+1) for i,x in enumerate(p))==0 for k in range(3))
cols=[[J([0]*k+mul([-1,1],p)) for k in (0,1)] for p in (L3,L4)]
D=add(mul(cols[0][0],cols[1][1]),[-x for x in mul(cols[0][1],cols[1][0])])
assert D==[F(x,9) for x in [0]*4+mul(pw([-1,1],6),[6,-15,10])]
print("Four exact integrated column polynomials:",cols)
print("Determinant = T^4 (T-1)^6 (10 T^2-15 T+6)/9")

