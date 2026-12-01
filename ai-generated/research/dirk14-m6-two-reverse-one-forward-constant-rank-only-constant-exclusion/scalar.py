#!/usr/bin/env python3
"""Rational Gram and literal paid-degree/dimension checks for the rank-only proof."""
from fractions import Fraction as F
from math import comb
L=[[(-1)**(n-k)*comb(n,k)*comb(n+k,k) for k in range(n+1)]
   for n in range(8)]
def inner(p,q):
    return sum((F(a*b,i+j+1) for i,a in enumerate(p) for j,b in enumerate(q)),F(0))
assert all(sum(p)==1 for p in L)
assert all(inner(L[i],L[j])==(F(1,2*i+1) if i==j else F(0))
           for i in range(7) for j in range(7))
D=[F((i+1)*L[7][i+1],56) for i in range(7)]
b_s=inner([0]+D,[1])
assert b_s==F(1,56)
assert b_s-b_s*b_s*sum(2*j+1 for j in range(7))==F(1,448)
assert {i+j for i in range(3) for j in range(8)}==set(range(10))
assert 17-1-8==8 and (5-1)+(6-1)==9
print("exact P6 Gram and literal endpoint: b_s=1/56, Schur=1/448; paid q degrees 0..9; pure ranks 4+5 > 8")
