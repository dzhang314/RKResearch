#!/usr/bin/env python3
"""Exact generic rational-shift identity in Q[X,K,lambda,alpha,v,w,Delta]."""
from fractions import Fraction as Q
from math import comb
Z=(0,)*7
def p(v):
    return {m:Q(b) for m,b in v.items() if b} if isinstance(v,dict) else ({Z:Q(v)} if v else {})
def add(a,b,s=1):
    z=dict(a)
    for m,c in b.items():z[m]=z.get(m,0)+s*c
    return p(z)
def mul(a,b):
    z={}
    for m,c in a.items():
        for n,d in b.items():
            k=tuple(i+j for i,j in zip(m,n))
            z[k]=z.get(k,0)+c*d
    return p(z)
def v(i):return {Z[:i]+(1,)+Z[i+1:]:Q(1)}
def origin(a):return {m:c for m,c in a.items() if m[0]==0}
def shift(a):
    out={}
    for (i,*m),c in a.items():
        out=add(out,{(j,*m):c*comb(i,j) for j in range(i+1)})
    return out
x,K,lam,a,vv,w,d=(v(i) for i in range(7))
R=add(w,mul(x,d),-1)
S=add(x,lam,-1)
A=add(mul(add(mul(K,x),p(1),-1),S),mul(mul(a,vv),x))
B=mul(R,S)
assert origin(A)==lam
assert origin(B)==mul(p(-1),mul(w,lam))
C=add(mul(w,A),B);assert not origin(C)
E={(i-1,*m):c for (i,*m),c in C.items()}
assert mul(E,x)==C
G=add(mul(mul(vv,R),shift(A)),mul(shift(B),E),-1)
assert max(m[0] for m in G)==3
assert mul(x,G)==add(mul(mul(mul(vv,x),R),shift(A)),mul(shift(B),C),-1)
print("exact degree-three rational-shift numerator and origin F(0)=-1/w")
