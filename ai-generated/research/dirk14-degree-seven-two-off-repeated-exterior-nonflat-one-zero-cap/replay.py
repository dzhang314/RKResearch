#!/usr/bin/env python3
"""Nonflat off pair: all actual fourth MG reads fail at a fully split place."""
from hashlib import sha256
from pathlib import Path
from itertools import permutations
import sympy as S
here=Path(__file__).resolve().parent.parent
pins=(
    ("dirk14-degree-seven-five-shared-first-off-timing",
     "e5200c7fd35ac57b6aa10b159d5ab6fcf9d04cf15268fbd512c156cea24f979f"),
    ("dirk14-degree-seven-five-shared-usable-donor-lemma",
     "ac8565985b930a520e7d0610077c7c78faf984d7a329c173d0c395777ebde728"),
    ("dirk14-degree-seven-two-off-repeated-exterior-final-old-cap",
     "3c5d1970681250ddbc9010ffcef1abb609658858c562595be03066743d316309"),
)
for name,wanted in pins:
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
    counts=[0,0,0,0,0]
    survivors=[]
    for s in R:
      for t0,u0,v0 in permutations([k for k in V if k!=s],3):
        t,u,v=[div(z,s)for z in (t0,u0,v0)]
        xs=[0,1,t]
        rt=row(cards(xs),t,{})
        T=rt[1]
        assert T
        B=div(D(rt,xs,t,3),T)
        Kt=div(D(rt,xs,t,4),T)
        ft=[0,div(1,2),T]
        Lt=div(dot(rt,ft),T)
        xs.append(u)
        C=cards(xs)
        den=(1-B*C[1][3])%p
        num=integ(C[1],u)
        if not den:
            if not num:survivors.append((s,t0,u0,v0,'upole'))
            counts[0]+=1
            continue
        U=div(num,den)
        if not U:
            counts[1]+=1
            continue
        ru=row(C,u,{3:B*U})
        assert ru[1]==U
        Ku=div(D(ru,xs,u,4),U)
        fu=ft+[U]
        Lu=div(dot(ru,fu),U)
        Kv=aff(t,u,Kt,Ku,v)
        xs.append(v)
        C=cards(xs)
        den=(1-B*C[1][3]-Kv*C[1][4])%p
        num=integ(C[1],v)
        if not den:
            if not num:survivors.append((s,t0,u0,v0,'vpole'))
            counts[2]+=1
            continue
        Vv=div(num,den)
        if not Vv:
            counts[3]+=1
            continue
        rv=row(C,v,{3:B*Vv,4:Kv*Vv})
        assert rv[1]==Vv
        fv=fu+[Vv]
        Lv=div(dot(rv,fv),Vv)
        if Lv==aff(t,u,Lt,Lu,v):survivors.append((s,t0,u0,v0,'fourth'))
        counts[4]+=1
    assert sum(counts)==720
    return R,counts,survivors

p=1237
assert S.isprime(p)
R,counts,survivors=work(p)
assert R==[184,435,507,731,803,1054]
assert 0 not in R and 1 not in R and len(set(R))==6
assert counts==[0,0,0,0,720] and not survivors
print("720 distinct literal heads: both tap pivots and all three G entries live.")
print("The original fourth affine MG/G residual fails at all 720 heads.")
