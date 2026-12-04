#!/usr/bin/env python3
"""Exact five-stage dense-three decoder and genuine head profile ranks."""

import sympy as S
from functools import lru_cache
F=S.Rational
X=S.symbols('X')
A0=S.Matrix([[0]*5,[F(1,2),0,0,0,0],[0,F(1,2),0,0,0],[0,0,1,0,0],[F(1,6),F(1,3),F(1,3),F(1,6),0]])
D0=S.Matrix([[1,0,0,0,0],[-3,2,2,1,-2],[2,-2,-2,-1,3]])
@lru_cache(None)
def n(t):return 1+sum(map(n,t))
@lru_cache(None)
def trees(k):
    if k==1:return [()]
    prior=[v for j in range(1,k)for v in trees(j)]
    def rec(i,r):
        if r==0:yield ()
        for j in range(i,len(prior)):
            t=prior[j];a=n(t)
            if a>r:break
            for tail in rec(j,r-a):yield (t,)+tail
    return list(rec(0,k-1))
@lru_cache(None)
def exact_profile(t):
    u=S.ones(5,1)
    for v in t:u=u.multiply_elementwise(n(v)*A0*exact_profile(v))
    return u
def h(t):return S.expand(X**(n(t)-1)-(S.Matrix([[1,X,X**2]])*D0*exact_profile(t))[0])
all4=[t for j in range(1,4)for t in trees(j)]
assert all(h(t)==0 for t in all4)

assert D0[0,:]==S.eye(5)[0,:] and sum([D0[i,:]for i in range(3)],S.zeros(1,5))==S.eye(5)[4,:]
assert sum([D0[i,:]/(i+1)for i in range(3)],S.zeros(1,5))==A0[4,:]
assert all(exact_profile(t)[4]==1 for j in range(1,6)for t in trees(j))
for k in range(4,10):
 short=lambda t:all(n(v)<=3 for v in t)
 B=[t for i in range(1,k+1)for t in trees(i)if short(t)]
 C=[t for i in range(1,k+1)for t in trees(i)]
 m=lambda t:list(exact_profile(t))+[int(j==n(t))for j in range(1,k+1)]
 polys=[S.Poly(h(t),X)for t in B]
 assert all(p.rem(S.Poly(X*(X-1),X)).is_zero for p in polys)
 print(k,len(B),S.Matrix([[p.nth(j)for j in range(k)]for p in polys]).rank(),S.Matrix([m(t)for t in B]).rank(),S.Matrix([m(t)for t in C]).rank())
Hs=[h(t)for t in trees(4)]
print("H4",set(Hs))
