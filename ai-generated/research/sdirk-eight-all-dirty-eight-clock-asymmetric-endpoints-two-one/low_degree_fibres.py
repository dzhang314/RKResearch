#!/usr/bin/env python3
"""Exact degree-two fibre exclusion by a stable cap and pseudo-remainders."""
from phase_core import *

def low_degree_certificate(f,eq,gu,cap):
    Eu=list(map(prim,eq));Gu=list(map(prim,gu))
    place=None
    for pp in primerange(11,401):
        p=int(pp)
        try:fh=nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in f.coeffs()],p)
        except ValueError:continue
        if fh.degree()!=f.degree():continue
        for h0,e in fh.roots():
            if e!=1:continue
            h0=int(h0);D=[modulo(x,p,h0) for x in Eu]
            if not any(u.degree()==deg(z)[1] for u,z in zip(D,eq)):continue
            g=reduce(lambda a,b:a.gcd(b),D)
            if g.degree()!=cap:continue
            place=(p,h0,g);break
        if place:break
    if place is None:return ('no stable low-degree place',cap)
    p,h0,g=place
    active=[i for i,r in enumerate(Gu) if modulo(r,p,h0).gcd(g).degree()>0]
    m=f/f.leading_coefficient()
    def trim(a):
        while a and not a[-1]:a.pop()
        return a
    def tofield(A):
        a=[[] for _ in range(deg(A)[1]+1)]
        for (i,j),c in A.to_dict().items():
            s=a[j];n=int(i)+1
            if len(s)<n:s.extend([0]*(n-len(s)))
            s[i]=c
        return trim([fmpq_poly(c)%m for c in a])
    def mulf(a,b):
        if not a or not b:return []
        s=[fmpq_poly() for _ in range(len(a)+len(b)-1)]
        for i,x in enumerate(a):
            for j,y in enumerate(b):s[i+j]=(s[i+j]+x*y)%m
        return trim(s)
    def prem(a,b):
        a=a.copy();assert b
        while len(a)>=len(b):
            c=a[-1];d=b[-1];n=len(a)-len(b)
            a=[(x*d)%m for x in a]
            for i,x in enumerate(b):a[n+i]=(a[n+i]-c*x)%m
            trim(a)
        return a
    rows=list(map(tofield,eq))
    gs={i:tofield(gu[i]) for i in active}
    def test(Q,origin):
        if len(Q)!=cap+1 or any(prem(R,Q) for R in rows):return None
        accum=[fmpq_poly([1])];used=[]
        for i in active:
            G=prem(gs[i],Q)
            accum=prem(mulf(accum,prem(mulf(G,G),Q)),Q)
            used.append(i)
            if not accum:return ('low-degree exact guard support',p,h0,str(g),origin,used)
        return None
    for i in active:
        if (ans:=test(gs[i],('guard',i))):return ans
    sh,sd=symbols('sh sd');dom=QQ.poly_ring(sh)
    def pp(Q):
        z={}
        for (i,j),c in Q.to_dict().items():z[j,]=z.get((j,),0)+QQ.to_sympy(QQ.convert(c))*sh**int(i)
        return Poly.from_dict(z,sd,domain=dom)
    def fld(z):
        t=Poly(z,sh,domain=QQ)
        return fmpq_poly([Fq(int(c.numerator),int(c.denominator)) for c in reversed(t.all_coeffs())])%m
    sources=[(0,i,gu[i]) for i in active]+[(1,j,R) for j,R in enumerate(eq)]
    candidates=[(p0,p1) for p0,p1 in combinations(sources,2) if p0[0] or p1[0]]
    cached={(t,i):pp(P) for t,i,P in sources if deg(P)[1]>=cap}
    for (t,i,A),(s,j,B) in sorted(candidates,key=lambda uv:sum(deg(z[-1])[1] for z in uv)):
        if (t,i) not in cached or (s,j) not in cached:continue
        for r in reversed(cached[t,i].subresultants(cached[s,j])):
            if r.degree()!=cap:continue
            Q=trim([fld(a) for a in reversed(r.all_coeffs())])
            if (ans:=test(Q,((t,i),(s,j)))):return ans
    return ('unresolved low-degree exact guard support',p,h0,str(g),active)
