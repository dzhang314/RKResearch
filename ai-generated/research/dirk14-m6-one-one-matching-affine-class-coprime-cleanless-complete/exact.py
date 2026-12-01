#!/usr/bin/env python3
"""Exact coefficient audit for the affine pure-sixth live-two reciprocal test."""
from fractions import Fraction as F
def add(a,b,w=1):
    c=a.copy()
    for m,v in b.items():c[m]=c.get(m,0)+w*v
    return {m:c for m,c in c.items() if c}
def mul(a,b):
    c={}
    for (i,j),x in a.items():
        for (k,l),y in b.items():
            h=(i+k,j+l);c[h]=c.get(h,0)+x*y
    return {m:c for m,c in c.items() if c}
def sc(a,k):return {m:k*v for m,v in a.items() if k*v}
A={(1,0):F(1)};B={(0,1):F(1)}
A2=mul(A,A)
# The paid third gives alpha*z_inverse=6beta-alpha². For the pure-sixth
# two missing reciprocal sites, m+n=-2alpha/3, as its divided difference.
az=add(sc(B,6),A2,-1)
assert add(add(B,az),sc(B,-4))==add(sc(B,3),A2,-1)
mn=add(A2,sc(B,3),-1)
disc=add(sc(A2,F(4,9)),sc(mn,4),-1)
assert disc==add(sc(B,12),sc(A2,F(32,9)),-1)
# Reinterpret A as u+v and B as (u-v)^2, using 4uv=A²-B.
assert add(sc(add(A2,B,-1),3),sc(A2,F(32,9)),-1)==add(sc(A2,F(-5,9)),sc(B,-3))
print("actual pure-sixth live index 2: discriminant -5(u+v)^2/9-3(u-v)^2")
