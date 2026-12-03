#!/usr/bin/env python3
"""The fourth original centered read for a literal third-proper erasure."""
from itertools import permutations
import sympy as S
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
    def quad(xs,ys,v):return dot([ev(a,v)for a in cards(xs)],ys)
    counts=[0,0,0,0]
    survive=[]
    for e in V:
      for s,t0,v0 in permutations([a for a in V if a!=e],3):
        t,z,v=[div(a,s)for a in (t0,e,v0)]
        fp=12*(2*t-1)*(z-t)%p
        fx=2*t**3*(2-t)*(z-1)%p
        if not fp or not fx:
            counts[0]+=1
            survive.append((s,t0,e,v0,'erased cubic pole',fp,fx))
            continue
        hs=div(1,6)
        ht=div(fx,fp)
        C=[0,1,t]
        L=cards(C)
        rt=row(L,t,{2:ht})
        kt3=div(D(rt,C,t,3),ht)
        assert aff(1,t,div(3,2),kt3,z)==(1+t)%p
        kt4=div(D(rt,C,t,4),ht)
        h0=[0,hs,ht]
        xh0=[a*b%p for a,b in zip(C,h0)]
        g1=div(1,2)
        gt=div(dot(rt,h0),ht)
        gz=aff(1,t,g1,gt,z)
        alpha=[f[2]for f in L]
        assert dot(alpha,[1,1,1])==dot(alpha,C)==0
        assert dot(alpha,[x*x%p for x in C])==1
        mu=(gz-dot(alpha,h0))%p
        u1=div(1,2)
        ut=div(dot(rt,xh0),ht)
        uz=(dot(alpha,xh0)+z*mu)%p
        gv=aff(1,t,g1,gt,v)
        uv=quad([1,t,z],[u1,ut,uz],v)
        kv3=aff(1,t,div(3,2),kt3,v)
        kv4=quad([1,t,z],[div(9,5),kt4,1+t+t*t],v)
        Cv=[0,1,t,v]
        Q=hull(Cv)
        fac=(Q[2]+Q[3]*kv3+kv4)%p
        Jv=integ(Q,v)
        if not fac:
            counts[1]+=1
            if not Jv:survive.append((s,t0,e,v0,'quartic polar'))
            continue
        if not Jv:
            counts[2]+=1
            continue
        hv=div(-Jv,fac)
        rv=row(cards(Cv),v,{2:hv,3:kv3*hv})
        assert D(rv,Cv,v,4)==kv4*hv%p
        read=(dot(rv,[(x-z)*h%p for x,h in zip(Cv,h0+[hv])])-hv*(uv-z*gv))%p
        counts[3]+=1
        if not read:survive.append((s,t0,e,v0,'true centered'))
    assert sum(counts)==840
    return R,counts,survive

p=1237
assert S.isprime(p)
R,counts,survivors=work(p)
assert R==[184,435,507,731,803,1054]
assert len(set(R))==6 and 0 not in R and 1 not in R
assert counts==[0,0,0,840] and not survivors
print("All 840 literal erased-third heads have both live scalar pivots and both live solved heights.")
print("The independent fourth U-zG read is nonzero on all 840 factors.")
