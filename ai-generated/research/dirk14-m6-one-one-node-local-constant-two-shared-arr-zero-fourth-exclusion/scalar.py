#!/usr/bin/env python3
"""Actual ARR pure fourth: both finite ratio branches and two true fifth types."""
from itertools import permutations
from math import isqrt
from sys import argv
from flint import nmod_poly,fq_default_poly_ctx,fmpz_mod_poly_ctx
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    nd=nmod_poly(list(D),p)
    grid=tuple(t for t in range(p) if int(nd(t))==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-t)%p for t in grid}==set(grid)
    K=fq_default_poly_ctx(p,2)
    md=fmpz_mod_poly_ctx(p)(list(map(int,K.base_field().modulus().coeffs())))
    assert md.degree()==2 and md.is_monic() and md.is_irreducible()
    X,O,Z=K([0,1]),K([1]),K([])
    o,zero=O[0],Z[0]
    rec=K([429])
    for t in grid:rec*=X-t
    assert rec==K(list(D))
    I=lambda f:K([0]+[a/(o*(i+1)) for i,a in enumerate(f)])
    q=3*X**2-7*X+3
    roots=q.roots(); rec=K([3]); assert sum(m for r,m in roots)==2
    for r,m in roots:
        assert q(r)==zero
        rec*=(X-r)**m
    assert rec==q
    def fit(rows,v):
        ans=Z
        for i,t in enumerate(rows):
            k=O
            for j,w in enumerate(rows):
                if i!=j:k*=(X-w)/(t-w)
            ans+=k*v[i]
        assert all(ans(t)==c for t,c in zip(rows,v))
        if direct:
            b=list(v)
            for j in range(1,len(rows)):
                for i in reversed(range(j,len(rows))):
                    b[i]=(b[i]-b[i-1])/(rows[i]-rows[i-j])
            res=Z
            for j in reversed(range(len(rows))):res=res*(X-rows[j])+b[j]
            assert res==ans
        return ans
    def det(A):
        ans=o;n=len(A)
        for i in range(n):
            j=next((j for j in range(i,n) if A[j][i]!=zero),None)
            if j is None:return zero
            if i!=j:A[i],A[j]=A[j],A[i];ans=-ans
            a=A[i][i];ans*=a
            for j in range(i+1,n):
                t=A[j][i]/a
                for k in range(i+1,n):A[j][k]-=t*A[i][k]
        return ans
    def syl(f,g):
        Q=[[f[i-j] if 0<=i-j<=3 else zero for i in range(7)] for j in range(4)]
        Q+=[[g[i-j] if 0<=i-j<=4 else zero for i in range(7)] for j in range(3)]
        return det([list(a) for a in zip(*Q)])
    count=0
    for rb,rs in permutations(grid,2):
        b,s=o*rb,o*rs
        W=O
        for d in grid:
            if d not in (rb,rs):W*=X-d
        for r,mm in roots:
            H=1+r*r-4*r
            assert H!=zero and r*(r-1)*(r+1)*(r-2)*(2*r-1)!=zero
            a=b*r;z=-b*r*(r+1)/H
            assert a!=z and all(t!=zero and all(t!=o*d for d in grid) for t in (a,z))
            p3=X*(X-a)*(X-b);p4=(X-z)*p3;ph=I(p3);p1=I(X*p3)
            assert all(ph(t)!=zero for t in (a,b,z))
            e1=(p1(b)/ph(b)-p1(a)/ph(a))/(b-a);e0=p1(a)/ph(a)-a*e1
            assert e0==z and e1!=zero
            l=K([0,e1])
            assert all(p1(t)==ph(t)*(l(t)+z) for t in (a,b,z))
            P,Q=I(p4),I(X*p4)
            old=(a,b,z,zero)
            V=fit(old,[Q(t)/ph(t) for t in old[:3]]+[zero])
            assert l(s)!=zero
            assert Q(s)*l(s)-P(s)*V(s)!=zero
            if direct:
                assert Q(s)-(P(s)/l(s))*V(s)!=zero
            F,G=ph(a)*W(z),ph(z)*W(a)
            assert F*G*(G-F)!=zero
            th=(G*z-F*a)/(G-F)
            assert th!=a and th!=z
            U=ph(a)*(a-th)*W;Td=W(a)*(X-th)
            assert U(a)==ph(a)*Td(a) and U(z)==ph(z)*Td(z)
            old=X*(X-a)*(X-z)
            f,ef=divmod(P*Td-U*l,old);g,eg=divmod(Q*Td-U*V,old)
            assert ef.is_zero() and eg.is_zero()
            assert f.degree()==3 and g.degree()==4 and f.gcd(g).degree()==0
            if direct:assert syl(f,g)!=zero
            count+=mm
    assert count==60
    print(p,"60 ARR pure-fourth branches: actual new-mark and full (3,4) regular fifth both fail")
