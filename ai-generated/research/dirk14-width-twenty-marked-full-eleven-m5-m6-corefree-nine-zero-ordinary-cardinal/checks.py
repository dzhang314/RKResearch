#!/usr/bin/env python3
"""Exact proper-root cardinal integrals and denominator-free primitive identity."""
import sys
from math import isqrt
from fractions import Fraction as Q
mode = sys.argv[1] if len(sys.argv)>1 else "standard"
assert mode in ("standard","direct")

D = [1,-27,225,-825,1485,-1287,429]
G = [0,*D]

def ev(poly,x,mod):
    if mode=="direct":
        return sum(a*pow(x,j,mod) for j,a in enumerate(poly))%mod
    v=0
    for a in reversed(poly):
        v=(v*x+a)%mod
    return v

def divide(poly,a,mod):
    if mode=="direct":
        # ascending long division by X-a
        w=[z%mod for z in poly];out=[0]*(len(w)-1)
        for j in range(len(out)-1,-1,-1):
            out[j]=w[j+1];w[j]=(w[j]+a*out[j])%mod;w[j+1]=0
        assert w==[0]*len(w)
        return out
    q=[poly[-1]%mod]
    for v in poly[-2:0:-1]:
        q.append((v+a*q[-1])%mod)
    assert (poly[0]+a*q[-1])%mod==0
    return q[::-1]

def primitive(poly,x,mod):
    if mode=="direct":
        return sum(c*pow(x,j+1,mod)*pow(j+1,-1,mod)
                   for j,c in enumerate(poly))%mod
    return ev([0]+[(v*pow(j+1,-1,mod))%mod
                   for j,v in enumerate(poly)],x,mod)

for prime,target in [(1237,263),(1361,141)]:
    assert all(prime%d for d in range(2,isqrt(prime)+1))
    assert 429%prime and all(j%prime for j in range(1,9))
    roots=[a for a in range(prime) if ev(D,a,prime)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    prod=1;n=0
    for a in roots:
        p=divide(G,a,prime)
        assert ev(p,a,prime)!=0
        for r in roots:
            if r==a: continue
            f=primitive(p,r,prime)
            assert f
            prod=prod*f%prime
            n+=1
    assert n==30 and prod==target
    print(f"Proper distinct cardinal integrals: p={prime}, roles={n}, product={prod}.")

# The remaining local primitive identity is stated symbolically in the proof.
# Compare its coefficients in the polynomial u using exact rationals.
# J[x(x-2)(x-u)](u) = -u**4/12+u**3/3.
J0={3:Q(1,3),4:Q(-1,12)}
# J[x(x-1)(x-2)(x-u)](u) = -u**5/20+u**4/4-u**3/3.
J1={3:Q(-1,3),4:Q(1,4),5:Q(-1,20)}
def add(a,b):
    return {k:a.get(k,Q(0))+b.get(k,Q(0)) for k in set(a)|set(b)}
def scale(a,m):
    return {k:m*v for k,v in a.items()}
L=scale(add(add({k+1:v for k,v in J1.items()},scale(J1,-1)),scale(J0,Q(1,5))),20)
R={3:Q(8),4:Q(-12),5:Q(6),6:Q(-1)}
assert {k:v for k,v in L.items() if v}==R
print("Denominator-free early second-proper primitive contact = -u^3 (u-2)^3.")
