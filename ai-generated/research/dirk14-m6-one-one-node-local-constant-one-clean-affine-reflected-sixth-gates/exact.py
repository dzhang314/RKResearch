#!/usr/bin/env python3
"""Exact polynomial coefficient gates for the two actual affine-reflected sixth types."""
from fractions import Fraction as F
from itertools import combinations
Z=(0,)*10
def norm(d):return {m:F(c) for m,c in d.items() if c}
def c(a):return norm({Z:a})
def v(i):return {tuple(int(j==i) for j in range(10)):F(1)}
def add(u,v,s=1):
    w=u.copy()
    for m,a in v.items():w[m]=w.get(m,0)+s*a
    return norm(w)
def scale(u,a):return norm({m:a*b for m,b in u.items()})
def mul(u,v):
    w={}
    for m,a in u.items():
        for n,b in v.items():
            z=tuple(i+j for i,j in zip(m,n))
            w[z]=w.get(z,0)+a*b
    return norm(w)
def prod(A,B):
    T=[{} for _ in range(len(A)+len(B)-1)]
    for j,a in enumerate(A):
        for k,b in enumerate(B):T[j+k]=add(T[j+k],mul(a,b))
    return T
def va(A,j):return A[j] if j<len(A) else {}
def polys(A,B,s=1):return [add(va(A,j),va(B,j),s) for j in range(max(len(A),len(B)))]
def sq(z):return mul(z,z)
def total(Z):
    ans={}
    for a in Z:ans=add(ans,a)
    return ans
D=[v(i) for i in range(5)]+[c(1)]
for k in range(1,5):
    h=[v(i+5) if i!=k else {} for i in range(5)]+[c(1)]
    S=h[k+1:];T=D[k+1:]
    G=polys(prod(D,S),prod(h,T),-1)
    assert G[4]==D[k] and all(not a for a in G[5:])
print("all four exact pure-sixth leading remainder coefficients are d_k")
v0=v(0);h5=v(1)
m5=F(1);m6=F(6,6-5)*m5;m7=F(7,7-5)*m6
assert m6==6 and m7==21
B=add(h5,scale(v0,m6))
d4=add(h5,B,-1)
assert d4==scale(v0,-6)
h4=scale(add(scale(sq(v0),m7),scale(mul(h5,v0),m6)),-1)
d3=add(h4,mul(B,d4),-1)
assert d3==scale(sq(v0),15)
print("weighted sixth, live index five: d4=-6v and d3=15v²")
d=tuple(v(i) for i in range(5))
sigma=total(d);squares=total(sq(w) for w in d)
assert add(scale(squares,5),sq(sigma),-1)==total(sq(add(a,b,-1)) for a,b in combinations(d,2))
print("exact five-node ordered-field Cauchy identity")
