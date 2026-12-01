#!/usr/bin/env python3
"""Exact clock and four-variable coefficient check for the Cauchy gate."""
from fractions import Fraction as F
from itertools import combinations
Z=(0,)*4
def norm(d):return {m:F(c) for m,c in d.items() if c}
def c(a):return norm({Z:a})
def add(u,v):
    w=u.copy()
    for m,a in v.items():w[m]=w.get(m,0)+a
    return norm(w)
def scale(u,a):return norm({m:a*v for m,v in u.items()})
def mul(u,v):
    w={}
    for m,a in u.items():
        for n,b in v.items():
            k=tuple(i+j for i,j in zip(m,n))
            w[k]=w.get(k,0)+a*b
    return norm(w)
def sq(v):return mul(v,v)
def sub(u,v):return add(u,scale(v,-1))
def s(it):
    out={}
    for p in it:out=add(out,p)
    return out
t=tuple({tuple(int(i==j) for i in range(4)):F(1)} for j in range(4))
h=[c(1)]
for u in t:
    q=[{} for i in range(len(h)+1)]
    for i,p in enumerate(h):
        q[i]=sub(q[i],mul(p,u));q[i+1]=add(q[i+1],p)
    h=q
p=[{}]+h
I=[{}]+[scale(q,F(1,i+1)) for i,q in enumerate(p)]
S1=s(t);mass=s(map(sq,t))
d=scale(S1,F(-1,30))
R=[sub(v,add(scale(p[i-1],F(1,6)) if i else {},mul(d,p[i]) if i<len(p) else {})) for i,v in enumerate(I)]
assert not R[6] and not R[5]
assert R[4]==scale(sub(sq(S1),scale(mass,5)),F(1,120))
assert sub(scale(mass,4),sq(S1))==s(sq(sub(v,u)) for v,u in combinations(t,2))
print("Ip₅−p₅(x/6−S₁/30): exact x⁵ cancellation and x⁴=(S₁²−5 Σ tᵢ²)/120")
print("exact four-node Cauchy polynomial identity")
