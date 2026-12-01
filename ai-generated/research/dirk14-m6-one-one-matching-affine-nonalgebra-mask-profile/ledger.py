#!/usr/bin/env python3
"""Integer balances and exact rational masks for the literal on-mask profile."""
from fractions import Fraction as F
from itertools import product
from math import prod
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
count=0
for j in range(4):
    n=6-j
    for e in range(min(1,j)+1):
        for eps in range(min(1,j-e)+1):
            for h in range(j-e-eps+1):
                m=15-e-h-eps
                for a in range(j-e-eps-h+1):
                    for p in range(4-j):
                        ub=j-e-h-eps
                        assert max(p+m-9,n+m-12)<=m-6-j<m-j+e
                        assert m-9-n==ub
                        assert ub+2*p+a<=m+n+a-15<m-j+e-1
                        count+=1
print("on-mask q/qw and ordinary numerator degree cases",count)

profiles=[]
for j in range(4):
    for e in range(min(1,j)+1):
        for eps,p in product((0,1),range(4-j)):
            if eps and j-e<1: continue
            if not eps and p==0: continue
            profiles.append((j,e,eps,p))
for j,e,eps,p in profiles:
    k=14-j+eps
    n=6-j
    A=2+eps+2*n
    marks=j-e-eps
    assert 0<=marks<=2
    if eps and j==1:
        assert marks==0 and k==14 and A==13 and p<=2
    if eps and j==2:
        assert k==13 and A==11 and p<=1
    if eps and j==3:
        assert k==12 and A==9 and p==0 and marks>=1
    if not eps and j==0:
        assert k==14 and A==14 and 1<=p<=3
        assert max(A,k+p-1)-p<=13 and max(A,p+11)==14
    if not eps and j==1:
        assert k==13 and A==12 and 1<=p<=2
        if e==1: assert max(A,k+p-1)-p<=12 and max(A,p+10)==12
    if not eps and j==2:
        assert k==12 and A-p==9 and p==1 and marks>=1
print("marked/separate actual square-node degree alternatives",len(profiles))
w=(F(2,7),F(-4,3),F(9,5))
d=(w[1]-w[2],w[2]-w[0],w[0]-w[1])
mu,kap,eta=F(5,3),F(-7,2),F(4,7)
q=tuple((mu*t*u-eta*u)/kap for u,t in zip(d,w))
assert all(d) and sum(d)==sum(q)==sum(u*t for u,t in zip(d,w))==0
qw=sum(u*t for u,t in zip(q,w))
assert qw==mu*sum(u*t*t for u,t in zip(d,w))/kap and qw
tau=F(-2,3)
for k in (12,13,14):
    xs=tuple(F(j*j+2*j-7,2+j%3) for j in range(k))
    assert len(set(xs))==k and tau not in xs
    if direct:
        weights=[]
        for t in xs:
            co=[F(1)]
            for z in xs:
                if z==t: continue
                nxt=[F(0)]*(len(co)+1)
                for l,c in enumerate(co):
                    nxt[l]-=z*c/(t-z)
                    nxt[l+1]+=c/(t-z)
                co=nxt
            weights.append(co[-1])
    else:
        weights=[1/prod(t-z for z in xs if z!=t) for t in xs]
    assert sum(weights)==0
    for e in (0,1):
        assert sum(w*t**e/(t-tau) for t,w in zip(xs,weights))==-tau**e/prod(tau-t for t in xs)
    vals=[(t-tau)**2*(3*t*t+5)**2 for t in xs]
    assert sum(w*v for w,v in zip(weights,vals))==0
    omit=5
    assert sum(w*v for i,(w,v) in enumerate(zip(weights,vals)) if i!=omit)==-weights[omit]*vals[omit]!=0
print("exact mask q=0, qw!=0 and independent pole/omitted term checks",3)
