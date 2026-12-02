#!/usr/bin/env python3
"""Independent FLINT check: factor the scalar eigenpolynomials first."""
from hashlib import sha256
from math import prod
import importlib.util
import fixed_data
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
spec=importlib.util.spec_from_file_location("fixed_five_clean", fixed_data.P/"replay.py")
base=importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)


def det(M,one):
    a=[r[:] for r in M];d=one
    for j in range(len(a)):
        i=next((i for i in range(j,len(a)) if not a[i][j].is_zero()),None)
        if i is None:return d*0
        if i!=j:a[i],a[j]=a[j],a[i];d=-d
        q=a[j][j]
        d=d*q
        for i in range(j+1,len(a)):
            u=a[i][j]/q
            for k in range(j+1,len(a)):a[i][k]=a[i][k]-u*a[j][k]
    return d


def pdet(M,C):
    # Independent literal coefficient convolution via the signed expansion.
    from itertools import permutations
    return sum((-1)**sum(pi[i]>pi[j] for i in range(len(pi)) for j in range(i+1,len(pi)))*
               prod(M[i][k] for i,k in enumerate(pi)) for pi in permutations(range(len(M))))


def check(p):
    B,R,_=base.setup(p)
    C=fmpz_mod_poly_ctx(p); T=C.gen()
    L=B.cards(R)
    B6=[[B.J(B.sc([0]+L[s],B.inv(s)),r) for s in R] for r in R]
    total=0
    for z in R:
        j=R.index(z)
        M=[[C([q])-(r-z)*T*(i==k) for k,q in enumerate(row)]
           for i,(r,row) in enumerate(zip(R,B6))]
        f=pdet(M,C)
        assert f.degree()==5
        cofs=[(-1)**(i+j)*pdet([row[:j]+row[j+1:] for k,row in enumerate(M) if k!=i],C)
               for i in range(6)]
        c,fac=f.factor()
        assert c*prod(g**k for g,k in fac)==f and all(k==1 for _,k in fac)
        for g,_ in fac:
            K=fq_default_ctx(modulus=g.monic(),var="s")
            P=fq_default_poly_ctx(K); s=K.gen(); y=P([0,1])
            rho={r:P([K(int(a)) for a in q.coeffs()])(s)/L[r][5] for r,q in zip(R,cofs)}
            assert all(not q.is_zero() for q in rho.values())
            cards={r:P(L[r]) for r in R}
            vals=[]
            for k in range(3):
                q=y*sum(cards[r]*pow(r,k,p)/(r*rho[r]) for r in R)
                J=P([0]+[q[i]/(i+1) for i in range(q.degree()+1)])
                v=sum(cards[r]*rho[r]*J(r) for r in R)
                assert v.degree()<=4
                vals.append(v)
            E1=vals[1]-y*vals[0];E2=vals[2]-y*vals[1]
            assert E1.degree()==E2.degree()==5
            assert E1.gcd(E2).degree()==0
            total+=g.degree()
    assert total==30
    print(p, "FLINT independently verified",total,"spectral rows, degree-five coprime dirty pair")


if __name__=="__main__":
    for p in base.ROOTS:check(p)
