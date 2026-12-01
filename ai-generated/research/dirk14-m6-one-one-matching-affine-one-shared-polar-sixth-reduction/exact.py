#!/usr/bin/env python3
"""Exact shifted-polynomial and derivative-binomial identities for the true polar branch."""
from fractions import Fraction as Q
from math import comb
def add(a,b):
    out=a.copy()
    for m,v in b.items():out[m]=out.get(m,0)+v
    return {m:v for m,v in out.items() if v}
def sc(a,k):return {m:k*v for m,v in a.items() if k*v}
def mul(a,b):
    d={}
    for m,v in a.items():
        for n,w in b.items():
            r=tuple(i+j for i,j in zip(m,n))
            d[r]=d.get(r,0)+v*w
    return {m:v for m,v in d.items() if v}
c={(0,)*5:Q(1)}
def x(i):return {tuple(int(j==i) for j in range(5)):Q(1)}
X,A,B,k,v=(x(i) for i in range(5))  # Delta is recorded below as a separate coefficient
s=add(X,c)
au=add(A,mul(B,s))
bv=add(mul(v,add(A,mul(B,X))),c)
q0=mul(s,au);q1=mul(add(c,sc(mul(k,s),-1)),bv)
def ev_m1(f):
    return add({}, {(0,*m):sum(coef*(-1)**i for (i,*m1),coef in f.items() if tuple(m1)==tuple(m)) for (_, *m) in f})
assert not ev_m1(q0)
assert ev_m1(q1)==add(mul(v,add(A,sc(B,-1))),c)
# In Y=X+1, impose the constant coefficient v(A-B)+1=0.
Y=X
q0=mul(Y,add(A,mul(B,Y)))
q1=mul(mul(v,mul(B,Y)),add(c,sc(mul(k,Y),-1)))
def coeff(p,j):return {m[1:]:v for m,v in p.items() if m[0]==j}
assert coeff(q0,1)==coeff(A,0) and coeff(q0,2)==coeff(B,0)
assert coeff(q1,1)==coeff(mul(v,B),0) and coeff(q1,2)==coeff(sc(mul(k,mul(v,B)),-1),0)
print("exact polar cross-shift: constant and two shifted coefficients")
for l in range(4):
    M=[0]*l+[1]
    for j in range(l+1,7):
        M.append(Q(j+1,j-l)*M[-1])
    assert all(t==(0 if j<l else comb(j+1,l+1)) for j,t in enumerate(M))
print("five-node derivative moment coefficients for live indices 0 through 3 when lambda=ell+1")
