#!/usr/bin/env python3
"""F=0 balanced one-D/one-D with both outer endpoints S."""
from itertools import product
from sympy import QQ, sqrt
from sympy.polys.fields import field

K=QQ.algebraic_field(sqrt(15))
a0=K.convert(sqrt(15)/5)
F,m=field("m",K)
R=F.ring
Z,O=F.zero,F.one

def phase(star):
    return (0,1,-1 if star else 2),(1,1,3 if star else 1)

def measured(u,star):
    kap=1+2*u-u*u
    if star:
        guards=(u,u-1,u-2,kap)
        q=kap
    else:
        den=-2+u+4*u*u-u**3
        r=2*u*(3*u-2)/den
        q=1+4*u-4*u*u+2*r*u
        guards=(u,3*u-2,den,kap,q)
    return (O/2, kap/2, q/2),guards

def guard_strip(p,gs):
    if not p:
        return p
    for g in gs:
        while p.degree()>0:
            h=p.gcd(g.numer)
            if h.degree()==0:
                break
            p=p.exquo(h)
    return p.monic()

def denominator_audit(guards,*terms):
    for q in terms:
        assert guard_strip(q.denom,guards).degree()==0

def prefix(d,j,star,sign,a):
    aa,bb=phase(star)
    u=((1+sign*d)*m-bb[j])/aa[j]
    ts=tuple(sign*(aa[i]*u+bb[i]-m) for i in range(3))
    gs,phaseguards=measured(u,star)
    inds=[i for i in range(3) if i!=j]
    p,q=inds
    assert p==0 and not (ts[j]-m*d)
    x,y=ts[p],ts[q]
    rho=a*m
    ratio=2*gs[q]
    N,D=F(ratio.numer),F(ratio.denom)
    v0=N*(x-rho)*y-D*(y-rho)*x
    v1=D*(y-rho)-N*(x-rho)
    # lambda*M for sign -1, actual M for sign +1:
    #   2*(v0+v1*t)/w as a polynomial in t.
    w=N*(y-x)
    return (ts,gs,tuple(phaseguards),(x,y),j,v0,v1,w)

def constraint_module(H):
    """Exact K[m]/H arithmetic; assert invertibility of every denominator."""
    def inv(p):
        if p.degree()==0:
            return R.one.quo_ground(p.LC)
        s,t,g=p.gcdex(H)
        assert g.degree()==0
        return s.quo_ground(g.LC).rem(H)
    class E:
        def __init__(self,p):
            self.p=p.rem(H)
        def __add__(self,b):
            return E(self.p+Q(b).p)
        def __neg__(self):
            return E(-self.p)
        def __sub__(self,b):
            return self+-Q(b)
        def __rsub__(self,b):
            return Q(b)+-self
        __radd__=__add__
        def __mul__(self,b):
            return E(self.p*Q(b).p)
        __rmul__=__mul__
        def __truediv__(self,b):
            return E(self.p*inv(Q(b).p))
        def __rtruediv__(self,b):
            return Q(b)/self
        def __pow__(self,n):
            assert n>=0
            v=Q(1)
            for _ in range(n):
                v=v*self
            return v
    def Q(a):
        if isinstance(a,E):
            return a
        f=F(a)
        return E(f.numer*inv(f.denom))
    return Q

def interpolate(Q,xs,ys):
    p=[Q(0)]*len(xs)
    for i,(x,z) in enumerate(zip(xs,ys)):
        h=[z]
        for j,y in enumerate(xs):
            if j==i:
                continue
            k=[Q(0)]*(len(h)+1)
            inv=Q(1)/(x-y)
            for a,b in enumerate(h):
                k[a]-=b*y*inv
                k[a+1]+=b*inv
            h=k
        p=[a+b for a,b in zip(p,h)]
    return p

def at(Q,p,x):
    a=Q(0)
    for v in reversed(p):
        a=a*x+v
    return a

def affine_rows(H,a,fs,fg,rs,rg,j,k,f0,f1,fw,r1,rw,share):
    Q=constraint_module(H)
    mq=Q(m)
    aq=Q(a)
    lam=(Q(r1)*Q(fw))/(Q(f1)*Q(rw))
    def l4(t):
        return t**4-6*mq*mq*t*t/7+3*mq**4/35
    xs,gs,ys,hs=(tuple(Q(x) for x in group) for group in (fs,fg,rs,rg))
    A0=interpolate(Q,xs,[l4(x)/g for x,g in zip(xs,gs)])
    T=interpolate(Q,xs,gs)
    M=(2*Q(f0)/Q(fw),2*Q(f1)/Q(fw))
    def tr(A):
        return -35*((6-mq)*A[0]+mq*mq*(6-5*mq/3)*A[2])/(12*mq**4)
    fixed=(4-mq)*M[1]+10*aq*(1-mq/9)*at(Q,M,aq*mq)/mq
    rows=[(fixed+tr(A0),-tr(T))]
    for x,g in zip(ys,hs):
        rows.append((lam*at(Q,A0,x)-l4(x)/g,lam*(lam*g-at(Q,T,x))))
    if share:
        rows.append((l4(xs[j])/(gs[j]*hs[k]),lam))
    return rows

for missing in (K.zero,a0):
    print("missing", "central" if not missing else "noncentral",flush=True)
    a=F(missing)
    ds=[F(x) for x in (K.zero,a0,-a0) if x!=missing]
    gauss=[F(x)*m for x in (K.zero,a0,-a0)]
    rq=a*m
    stats={}
    for df,dg,j,k,st,sr in product(range(2),range(2),(1,2),(1,2),(False,True),(False,True)):
        f=prefix(ds[df],j,st,1,a)
        r=prefix(ds[dg],k,sr,-1,a)
        ft,fg,fu,fs,j,f0,f1,fw=f
        rt,rg,ru,rs,k,r0,r1,rw=r
        site=(*fs,*rs)
        guards=(m,*fu,*ru,*(x-d for x in site for d in gauss),
                *(site[j]-site[i] for j in range(4) for i in range(j)),
                f1,r1,f0+f1*rq,r0+r1*rq,fw,rw)
        if df==dg:
            guards+=((f1*rw)*fg[j]-(r1*fw)*rg[k],)
        if not all(guards):
            stats["rolezero"]=stats.get("rolezero",0)+1
            continue
        assert all(not p.denom.degree() for p in (f0,f1,r0,r1,fw,rw))
        n=(f0*r1-f1*r0).numer
        if not n:
            print("IDENTITY",df,dg,j,k,st,sr,flush=True)
            stats["identity"]=stats.get("identity",0)+1
            continue
        cand=guard_strip(n,guards)
        stats[(df==dg,cand.degree())]=stats.get((df==dg,cand.degree()),0)+1
        denominator_audit(guards,*fg,*rg,*guards)
        if cand.degree()==0:
            continue
        rows=affine_rows(cand,a,ft,fg,rt,rg,j,k,f0,f1,fw,r1,rw,df==dg)
        rem=cand
        for l,u in enumerate(rows):
            for v0 in rows[:l]:
                det=(u[0]*v0[1]-u[1]*v0[0]).p
                rem=rem.gcd(det)
                if rem.degree()==0:
                    break
            if rem.degree()==0:
                break
        if rem.degree()>0:
            print("SURVIVOR",df,dg,j,k,st,sr,rem.degree(),rem,flush=True)
            stats["survivor"]=stats.get("survivor",0)+1
    assert not stats.get("identity",0) and not stats.get("survivor",0)
    print("graph stats",stats,flush=True)
