#!/usr/bin/env python3
"""First-dirty spectral guard with literal determinants and product algebras."""
from collections import Counter
import fixed_data
# Avoid this script's own name when importing the byte-pinned fixed module.
import importlib.util
spec=importlib.util.spec_from_file_location("fixed_five_clean", fixed_data.P/"replay.py")
base=importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
from algebra import E, P, Split


def det(B,M):
    M=[list(row) for row in M]
    v=1
    for j in range(len(M)):
        i=next((i for i in range(j,len(M)) if M[i][j]%B.p),None)
        if i is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];v=-v
        a=M[j][j]%B.p
        z=B.inv(a)
        v=v*a%B.p
        for i in range(j+1,len(M)):
            m=z*M[i][j]%B.p
            for k in range(j+1,len(M)):M[i][k]=(M[i][k]-m*M[j][k])%B.p
    return v


def transforms(B,R,z,L):
    w=R.index(z)
    b6=[[B.J(B.sc([0]+L[s],B.inv(s)),r) for s in R] for r in R]
    def data(t):
        M=[[(u-t*(r-z)*(i==j))%B.p for j,u in enumerate(rows)]
           for i,(r,rows) in enumerate(zip(R,b6))]
        c=[(-1)**(i+w)*det(B,[row[:w]+row[w+1:] for j,row in enumerate(M) if j!=i])%B.p
           for i in range(6)]
        return (det(B,M),*c)
    f,*cc=[B.interp(vals) for vals in zip(*(data(t) for t in range(6)))]
    assert tuple(B.at(p,6) for p in (f,*cc))==data(6)
    assert len(f)==6 and f[-1]
    return B.sc(f,B.inv(f[-1])),{r:B.sc(c,B.inv(L[r][5])) for r,c in zip(R,cc)}


def gcd(B,a,b):
    while b:a,b=b,B.rem(a,b)
    return B.sc(a,B.inv(a[-1])) if a else []


def spectral(B,F,R,L,rho):
    n=0
    try:
        Q=E(B,F); M=P(Q)
        r0={r:Q.rem(rho[r]) for r in R}
        assert all(r0.values())
        inv={r:Q.inv(v) for r,v in r0.items()}
        c={r:[Q.c(a) for a in L[r]] for r in R}
        rks=[]
        for k in range(3):
            p0=M.sum(M.scale([[]]+c[r],Q.sc(inv[r],pow(r,k,B.p)*B.inv(r))) for r in R)
            j0=[[]]+[Q.sc(a,B.inv(i+1)) for i,a in enumerate(p0)]
            Rk=M.sum(M.scale(c[r],Q.mul(r0[r],M.ev(j0,Q.c(r)))) for r in R)
            assert len(Rk)<=5
            rks.append(Rk)
        e1=M.sub(rks[1],[[]]+rks[0])
        e2=M.sub(rks[2],[[]]+rks[1])
        assert len(e1)==len(e2)==6, (B.p,F)
        Q.inv(e1[-1])
        Q.inv(e2[-1])
        assert M.gcd(e1,e2)==[[1]], (B.p,F)
        return Q.d
    except Split as s:
        for v in s.polys:n+=spectral(B,v,R,L,rho)
        return n


def run(p):
    B,R,_=base.setup(p)
    L=B.cards(R)
    total=0; deg3=0; signatures=[]
    for z in R:
        F,r=transforms(B,R,z,L)
        assert gcd(B,F,B.trim(i*a for i,a in enumerate(F) if i))==[1]
        assert all(gcd(B,F,v)==[1] for v in r.values())
        d=spectral(B,F,R,L,r)
        assert d==5
        signatures.append(d)
        total+=d
    assert total==30
    print(p, "fixed z fibers", signatures,
          "| all 30 ratio rows live, both degree-five gates, affine gcd 1 and no infinity")


if __name__=="__main__":
    for p in base.ROOTS:run(p)
