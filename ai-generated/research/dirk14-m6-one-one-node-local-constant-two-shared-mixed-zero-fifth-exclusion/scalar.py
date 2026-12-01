#!/usr/bin/env python3
"""Mixed ARA/RAA zero fifth: exact paid quadratic/quintic branches and actual sixth tests."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, combinations
from math import isqrt
from sys import argv
from flint import nmod_poly, fq_default_poly_ctx, fmpz_mod_poly_ctx

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
for p in (202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    V=nmod_poly([0,1],p); DD=nmod_poly(list(D),p)
    grid=tuple(a for a in range(p) if int(DD(a))==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-a)%p for a in grid}==set(grid)
    rec=nmod_poly([429],p)
    for a in grid: rec*=V-a
    assert rec==DD
    MF=fmpz_mod_poly_ctx(p)
    inv=lambda q:pow(q%p,-1,p)
    @lru_cache(None)
    def field(d):
        K=fq_default_poly_ctx(p,d)
        mod=MF(list(map(int,K.base_field().modulus().coeffs())))
        assert mod.degree()==d and mod.is_monic() and mod.is_irreducible()
        return K
    def I(K,f):
        return K([0]+[a*inv(i+1) for i,a in enumerate(f)])
    def lagrange(K,rows,vals):
        X,O,Z=K([0,1]),K([1]),K([])
        out=Z
        assert all(u!=v for u,v in combinations(rows,2))
        for i,r in enumerate(rows):
            L=O
            for j,t in enumerate(rows):
                if i!=j:L*= (X-t)/(r-t)
            out+=L*vals[i]
        assert out.degree()<len(rows) and all(out(r)==v for r,v in zip(rows,vals))
        if direct:
            seq=list(vals)
            for j in range(1,len(rows)):
                for i in reversed(range(j,len(rows))):
                    seq[i]=(seq[i]-seq[i-1])/(rows[i]-rows[i-j])
            b=Z
            for j in reversed(range(len(rows))):b=b*(X-rows[j])+seq[j]
            assert b==out
        return out

    def setup(K,a,b,z):
        X,O,Z=K([0,1]),K([1]),K([])
        o,v=O[0],Z[0]
        b,z=o*b,o*z
        H=a*a+b*b-4*a*b
        F=(2*b-a)*(2*a-b)
        assert a!=v and b!=v and a!=b and H!=v and F!=v and a+b!=v
        assert H*z+a*b*(a+b)==v
        assert a!=v and all(a!=q for q in grid)
        p3=X*(X-a)*(X-b);h3=(X-a)*(X-b)*(X-z);p4=X*h3
        ph=I(K,p3); Ip3x=I(K,X*p3)
        assert h3(0)!=v and all(ph(t)!=v for t in (a,b,z))
        le=K([a*b*(a+b)/(5*F),-6*(a-b)**2/(5*F)])
        assert all(Ip3x(t)==ph(t)*le(t) for t in (a,b,z))
        l=le-z
        assert all(l(t)!=v for t in (v,a,b))
        g=I(K,p4);h=I(K,X*p4);s=I(K,X*X*p4)
        A=lagrange(K,(a,b,z),tuple(h(t)/ph(t) for t in (a,b,z)))
        assert all(g(t)==ph(t)*l(t) for t in (a,b,z))
        qm=A-X*l-(A(0)-X*l(0))*h3/h3(0)
        rm=h-X*g
        Q,qr=divmod(qm,X);R,rr=divmod(rm,X**3)
        assert qr.is_zero() and rr.is_zero() and Q.degree()==R.degree()==3
        Q0=p4*I(K,ph)-ph*g
        Q1=-p4*(X-le)+g+ph*l
        Q2=-l
        assert Q0.degree()<=8 and Q1.degree()<=5 and Q2.degree()<=1
        M=Q0*Q**2 + Q1*X**2*R*Q + Q2*X**4*R**2
        div=X**3*h3**2
        P,rem=divmod(M,div)
        assert rem.is_zero() and P.degree()==5 and P[5]!=v and M==P*div
        W=O
        for t in grid:
            if t!=z and t!=b:W*=X-t
        assert W.degree()==4 and W(a)!=v
        return (a,b,z,h3,p4,ph,le,l,A,g,h,s,Q,R,P,W,(Q0,Q1,Q2))

    def det_nonzero(cols,z,o):
        A=[list(row) for row in zip(*cols)]
        n=len(A); u=o
        for i in range(n):
            j=next((j for j in range(i,n) if A[j][i]!=z),None)
            if j is None:return z
            if j!=i:A[j],A[i]=A[i],A[j];u=-u
            v=A[i][i]; u*=v
            for j in range(i+1,n):
                s=A[j][i]/v
                for k in range(i+1,n):A[j][k]-=s*A[i][k]
        return u
    def sylvester(f,g,m,n,z,o):
        cols=[[f[i-j] if 0<=i-j<=m else z for i in range(m+n)] for j in range(n)]
        cols+=[[g[i-j] if 0<=i-j<=n else z for i in range(m+n)] for j in range(m)]
        return det_nonzero(cols,z,o)

    C=Counter()
    for gb,gz in permutations(grid,2):
        early=(gb+gz)*V*V+(gb*gb-4*gb*gz)*V+gz*gb*gb
        assert early.degree()==2
        lc,fact=early.factor()
        rec=nmod_poly([int(lc)],p)
        for f,m0 in fact:
            pp=MF(list(map(int,f.coeffs())))
            assert pp.is_monic() and pp.is_irreducible()
            rec*=f**m0
        assert rec==early
        for f,mm0 in fact:
            e=f.degree()
            K=field(e);zero=K([])[0]
            earlyc=K(list(map(int,f.coeffs())))
            counts=None
            rt=earlyc.roots()
            assert sum(mm for a,mm in rt)==e
            recon=K([1]);x=K([0,1])
            for a,mm in rt:
                assert earlyc(a)==zero
                recon*=(x-a)**mm
            assert recon==earlyc
            for a,mm in rt:
                C["early"]+=mm*mm0
                a,b,z,h3,p4,ph,le,l,A,g,h,s,Q,R,P,W,ey=setup(K,a,gb,gz)
                X=K([0,1])
                assert P.gcd(X*h3*W*Q*R).degree()==0 and Q.gcd(R).degree()==0
                H=ph(a)*W*Q/W(a)-X**2*R
                assert P.gcd(H).degree()==0
                m1=(A(z)-X*l(z));m2=(A(b)-X*l(b))
                assert P.gcd(m1*m2).degree()==0
                lead,fcts=P.factor()
                assert lead==P[5] and lead!=zero
                bc=K([lead]);cts=Counter()
                for q,k in fcts:
                    assert q.is_monic() and q.is_irreducible()
                    bc*=q**k
                    cts[q.degree()]+=q.degree()*k
                assert bc==P and sum(cts.values())==5
                if counts is None:counts=cts
                else:assert cts==counts
            for d,num in counts.items():
                L=field(e*d);zero=L([])[0];XX=L([0,1])
                ef=L(list(map(int,f.coeffs())))
                rt=ef.roots()
                assert sum(ma for _,ma in rt)==e
                for a,ma in rt:
                    assert ef(a)==zero and a.frobenius(e)==a
                    a,b,z,h3,p4,ph,le,l,A,g,h,s,Q,R,P,W,ey=setup(L,a,gb,gz)
                    ct=0
                    for m,mm in P.roots():
                        assert P(m)==zero and m.frobenius(e*d)==m
                        if any(m.frobenius(e*j)==m for j in range(1,d) if d%j==0):continue
                        ct+=mm
                        C["roots"]+=mm*ma*mm0
                        assert all(q(m)!=zero for q in (XX,h3,W,Q,R))
                        u=m*m*R(m)/Q(m);ui=ph(a)*W(m)/W(a)
                        assert u!=zero and ui!=zero and ui-u!=zero
                        th=(ui*a-u*m)/(ui-u)
                        assert th!=m and th!=a
                        tmp=A-m*l
                        V1=tmp-tmp(0)*h3/h3(0)
                        assert V1(0)==zero
                        assert V1(b)!=zero and V1(z)!=zero
                        Ip5=h-m*g;Ixp5=s-m*h
                        assert V1(m)*u==Ip5(m)
                        rows=(a,b,z,m,zero)
                        values=[Ixp5(r)/ph(r) for r in rows[:3]]+[Ixp5(m)/u,zero]
                        V2=lagrange(L,rows,values)
                        Tn=ph(a)*(a-th)*W;Td=W(a)*(XX-th)
                        assert Tn(m)==u*Td(m) and Tn(a)==ph(a)*Td(a)
                        E1=Ip5*Td-Tn*V1; E2=Ixp5*Td-Tn*V2
                        base=XX*(XX-a)*(XX-m)
                        G1,e1=divmod(E1,base);G2,e2=divmod(E2,base)
                        assert e1.is_zero() and e2.is_zero()
                        assert G1.degree()==4 and G2.degree()==5 and G1.gcd(G2).degree()==0
                        if direct:
                            assert sylvester(G1,G2,4,5,zero,L([1])[0])!=zero
                            assert ey[0](m)+u*ey[1](m)+u*u*ey[2](m)==zero
                        C["proper"]+=2*mm*ma*mm0
                        C["weighted"]+=mm*ma*mm0
                        C["maxdeg"]=max(C["maxdeg"],e*d)
                    assert ct==num
    assert tuple(C[x] for x in ("early","roots","proper","weighted"))==(60,300,600,300)
    print(p,"60 mixed quadratic fibres, 300 paid full quintic fourths, 600 proper and 300 full (4,5) sixth tests; max field degree",C["maxdeg"])
