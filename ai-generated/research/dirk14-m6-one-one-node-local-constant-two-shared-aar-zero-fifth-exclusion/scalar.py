#!/usr/bin/env python3
"""True zero fifth: complete paid quintic branches and independent sixth tests."""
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

    def setup(K,a,b):
        X,O,Z=K([0,1]),K([1]),K([])
        o,v=O[0],Z[0]
        a,b=o*a,o*b
        H=a*a+b*b-4*a*b
        F=(2*b-a)*(2*a-b)
        assert a!=v and b!=v and a!=b and H!=v and F!=v and a+b!=v
        z=-a*b*(a+b)/H
        assert z!=v and all(z!=q for q in grid)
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
            if t!=a and t!=b:W*=X-t
        assert W.degree()==4 and W(z)!=v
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
    K=field(1)
    X,O,Z=K([0,1]),K([1]),K([])
    zero,one=Z[0],O[0]
    for ga,gb in permutations(grid,2):
        a,b,z,h3,p4,ph,le,l,A,g,h,s,Q,R,P,W,ey=setup(K,ga,gb)
        assert Q.gcd(R).degree()==0
        assert P.gcd(X*h3*W*Q*R).degree()==0
        H=ph(z)*W*Q/W(z)-X**2*R
        assert P.gcd(H).degree()==0
        m1=(A(a)-X*l(a));m2=(A(b)-X*l(b))
        assert P.gcd(m1*m2).degree()==0
        c,factors=P.factor()
        assert c==P[5] and c!=zero
        rec=K([c]);cnt=Counter()
        for f,k in factors:
            assert f.is_monic() and f.is_irreducible()
            rec*=f**k
            cnt[f.degree()]+=f.degree()*k
        assert rec==P and sum(cnt.values())==5
        C["early"]+=1
        for d,num in cnt.items():
            L=field(d)
            X,O,Z=L([0,1]),L([1]),L([])
            zero,one=Z[0],O[0]
            a,b,z,h3,p4,ph,le,l,A,g,h,s,Q,R,P,W,ey=setup(L,ga,gb)
            rs=0
            for m,mm in P.roots():
                assert P(m)==zero and m.frobenius(d)==m
                if any(m.frobenius(j)==m for j in range(1,d) if d%j==0):continue
                rs+=mm
                assert all(q(m)!=zero for q in (X,h3,W,Q,R))
                u=m*m*R(m)/Q(m);ui=ph(z)*W(m)/W(z)
                assert u!=zero and ui!=zero and ui-u!=zero
                th=(ui*z-u*m)/(ui-u)
                assert th!=m and th!=z
                if direct:
                    assert ey[0](m)+u*ey[1](m)+u*u*ey[2](m)==zero
                    pt=p4(m); lq=le(m); f0=ph(m)
                    assert pt*(I(L,ph)(m)-u*(m-lq))+(u-f0)*(g(m)-u*(lq-z))==zero
                tmp=A-m*l
                V1=tmp-tmp(0)*h3/h3(0)
                assert V1(0)==zero and V1(a)!=zero and V1(b)!=zero
                Ip5=h-m*g; Ixp5=s-m*h
                assert V1(m)*u==Ip5(m)
                rows=(a,b,z,m,zero)
                values=[Ixp5(r)/ph(r) for r in rows[:3]]+[Ixp5(m)/u,zero]
                V2=lagrange(L,rows,values)
                Tn=ph(z)*(z-th)*W;Td=W(z)*(X-th)
                assert Tn(m)==u*Td(m) and Tn(z)==ph(z)*Td(z)
                E1=Ip5*Td-Tn*V1; E2=Ixp5*Td-Tn*V2
                base=X*(X-z)*(X-m)
                G1,e1=divmod(E1,base);G2,e2=divmod(E2,base)
                assert e1.is_zero() and e2.is_zero()
                assert G1.degree()==4 and G2.degree()==5 and G1.gcd(G2).degree()==0
                if direct:assert sylvester(G1,G2,4,5,zero,one)!=zero
                C["paid"]+=mm
                C["mate"]+=2*mm
                C["weighted"]+=mm
                C["maxdeg"]=max(C["maxdeg"],d)
            assert rs==num
            X,O,Z=K([0,1]),K([1]),K([])
            zero,one=Z[0],O[0]
    assert tuple(C[x] for x in ("early","paid","mate","weighted"))==(30,150,300,150)
    print(p,"30 full leading quintics; 150 paid fourths; 300 proper-pure sixth rejects; 150 full (4,5) sixth tests; max extension",C["maxdeg"])
