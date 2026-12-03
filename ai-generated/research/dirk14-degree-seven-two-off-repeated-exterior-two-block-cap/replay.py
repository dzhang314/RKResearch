#!/usr/bin/env python3
"""The actual two-live-block local head at the fully split Lobatto place."""
from math import prod
from hashlib import sha256
from pathlib import Path
from itertools import permutations, combinations
import sympy as S
here=Path(__file__).resolve().parent.parent
for name,wanted in (
    ("dirk14-degree-seven-five-shared-usable-donor-lemma",
     "ac8565985b930a520e7d0610077c7c78faf984d7a329c173d0c395777ebde728"),
    ("dirk14-degree-seven-two-off-repeated-exterior-final-old-cap",
     "3c5d1970681250ddbc9010ffcef1abb609658858c562595be03066743d316309"),
):
    assert sha256((here/name/"SHA256SUMS").read_bytes()).hexdigest()==wanted
X=S.Symbol('X')
J=S.Poly(S.jacobi(6,1,1,2*X-1),X).monic()
def work(p):
    poly=[int(c.p)*pow(int(c.q),-1,p)%p for c in reversed(J.all_coeffs())]
    def div(a,b): return a*pow(b%p,-1,p)%p
    def ev(f,x): return sum(a*pow(x,j,p) for j,a in enumerate(f))%p
    def integ(f,x):return sum(div(a*pow(x,j+1,p),j+1)for j,a in enumerate(f))%p
    def hull(xs):
        f=[1]
        for x in xs:
            f=[(-x*a+b)%p for a,b in zip(f+[0],[0]+f)]
        return f
    def cards(xs):
        vals=[]
        for i,x in enumerate(xs):
            f=hull(xs[:i]+xs[i+1:])
            vals.append([div(a,ev(f,x))for a in f])
        return vals
    def row(C,z,D):
        return [(integ(f,z)+sum(a*f[i]for i,a in D.items()))%p for f in C]
    def dot(v,a):return sum(x*y for x,y in zip(v,a,strict=True))%p
    def D(r,xs,z,j):return (dot(r,[pow(x,j,p)for x in xs])-div(pow(z,j+1,p),j+1))%p
    def aff(t,u,yt,yu,v):return (yt+div((v-t)*(yu-yt),u-t))%p
    R=[i for i in range(p)if ev(poly,i)==0]
    if len(R)!=6: return
    V=R+[1]
    low=[]
    for v in R:
        for ys in combinations([y for y in V if y!=v],2):
            low.append(integ(hull([0,v,*ys]),v))
    assert len(low)==90 and all(low)
    n=0
    for a in R:
      for q in [r for r in R if r!=a]:
       for v in [r for r in R if r!=a and r!=q]:
        for s,t,u in permutations([1,a,q]):
           xs=[0,s,t,u,v]
           rv=row(cards(xs),v,{})
           assert all(rv[i] for i in (1,2,3))
           Qd=lambda y:prod(y-x for x in (s,t,u)if x!=y)%p
           hs=div(s**3,6)
           common=rv[1]*hs*Qd(s)%p
           ht,hu=[div(common,rv[i]*Qd(x))for i,x in ((2,t),(3,u))]
           assert ht and hu
           rt=row(cards(xs[:3]),t,{2:ht})
           gt=div(dot(rt,[0,hs,ht]),ht)
           Kt=div(D(rt,xs[:3],t,3),ht)
           Ks=div(3*s,2)
           Ku=aff(s,t,Ks,Kt,u)
           gu=aff(s,t,div(s,2),gt,u)
           ru=row(cards(xs[:4]),u,{2:hu,3:hu*Ku})
           read=(dot(ru,[0,hs,ht,hu])-hu*gu)%p
           assert read
           n+=1
    assert n==720
    return R

p=1237
assert S.isprime(p)
R=work(p)
assert R==[184,435,507,731,803,1054]
assert 0 not in R and 1 not in R and len(set(R))==6
print("All 90 degree-four literal donor hulls have nonzero primitive.")
print("All 720 local heads have three live fourth taps and fail the original third MH read.")
