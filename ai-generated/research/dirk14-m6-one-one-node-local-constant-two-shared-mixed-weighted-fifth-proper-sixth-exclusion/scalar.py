#!/usr/bin/env python3
"""Saturated opposite hull for mixed ARA/RAA, true known regular a."""
from itertools import permutations
from math import isqrt
from sys import argv
from flint import nmod_poly,fq_default_poly_ctx,fmpz_mod_poly_ctx
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    N=nmod_poly(list(D),p)
    grid=tuple(t for t in range(p) if int(N(t))==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-t)%p for t in grid}==set(grid)
    K=fq_default_poly_ctx(p,2)
    md=fmpz_mod_poly_ctx(p)(list(map(int,K.base_field().modulus().coeffs())))
    assert md.degree()==2 and md.is_monic() and md.is_irreducible()
    X,O,Z=K([0,1]),K([1]),K([])
    o,zero=O[0],Z[0];D0=K(list(D))
    rec=K([429])
    for t in grid:rec*=X-t
    assert rec==D0 and D0.compose(1-X)==D0
    I=lambda f:K([0]+[a/(o*(j+1)) for j,a in enumerate(f)])
    d=D0.derivative()
    C={}
    for t in grid:
        q,e=divmod(D0,X-t);assert e.is_zero() and d(t)!=zero
        c=I(X*(X-1)*q)(1);assert c!=zero
        C[t]=o*t*(t-1)/c
    def fit(rows,vals):
        ans=Z
        for a,f in zip(rows,vals):
            coeff=O
            for b in rows:
                if a!=b:coeff*=(X-b)/(o*(a-b))
            ans+=coeff*f
        assert all(ans(t)==u for t,u in zip(rows,vals))
        if direct:
            v=list(vals)
            for j in range(1,len(rows)):
                for i in reversed(range(j,len(rows))):
                    v[i]=(v[i]-v[i-1])/(o*(rows[i]-rows[i-j]))
            term=Z
            for j in reversed(range(len(rows))):term=term*(X-rows[j])+v[j]
            assert term==ans
        return ans
    def det(A):
        n=len(A);out=o
        for i in range(n):
            j=next((r for r in range(i,n) if A[r][i]!=zero),None)
            if j is None:return zero
            if i!=j:A[i],A[j]=A[j],A[i];out=-out
            a=A[i][i];out*=a
            for j in range(i+1,n):
                m=A[j][i]/a
                for k in range(i+1,n):A[j][k]-=m*A[i][k]
        return out
    def res(f,g,m,n):
        M=[[f[i-j] if 0<=i-j<=m else zero for i in range(m+n)] for j in range(n)]
        M+=[[g[i-j] if 0<=i-j<=n else zero for i in range(m+n)] for j in range(m)]
        return det([list(row) for row in zip(*M)])
    count=0
    for b,z in permutations(grid,2):
        bb,zz=o*b,o*z
        q=(bb+zz)*X*X+(bb**2-4*bb*zz)*X+zz*bb**2
        assert q.degree()==2 and q[2]!=zero
        roots=q.roots();rec=K([q[2]])
        assert sum(m for a,m in roots)==2
        missing=tuple(t for t in grid if t not in (b,z))
        W=O
        for t in missing:W*=X-t
        for a,ma in roots:
            assert q(a)==zero
            rec*=(X-a)**ma
            assert a!=zero and all(a!=o*t for t in grid)
            p3=X*(X-a)*(X-bb);p4=(X-zz)*p3;ph=I(p3)
            assert all(ph(t)!=zero for t in (a,bb,zz)) and W(a)!=zero
            xphi=I(X*p3)
            l1=(xphi(bb)/ph(bb)-xphi(a)/ph(a))/(bb-a)
            ell=K([xphi(a)/ph(a)-a*l1,l1])
            assert xphi(zz)==ell(zz)*ph(zz)
            for r in (b,z):
                rv=(1-r)%p
                dc,rem=divmod(D0,X-rv);assert rem.is_zero()
                ic=I(X*dc/(o*rv*d(rv)))
                vals=[]
                for t in missing:
                    assert ic(1-t)!=zero
                    vals.append(C[t]/ic(1-t))
                Q0=fit(missing,vals)
                Q1=fit(missing,[t*v for t,v in zip(missing,vals)])
                assert Q0(a)!=zero
                th=Q1(a)/Q0(a)
                assert th!=a and W(th)!=zero
                B=Q1-th*Q0
                f,rem=divmod(B,X-a)
                assert rem.is_zero() and f.degree()==2 and f[2]!=zero
                U=W*ph(a)*(a-th);V=(X-th)*W(a)
                E=p4*(I(ph)*V*V-U*V*(X-ell))+(U-ph*V)*(I(p4)*V-U*(ell-zz))
                g,rem=divmod(E,(X-a)**2)
                assert rem.is_zero() and g.degree()==8 and g[8]!=zero and f.gcd(g).degree()==0
                if direct:
                    assert res(f,g,2,8)!=zero
                    fm=f/f[2];rem=g%fm
                    assert rem[0]**2-fm[1]*rem[0]*rem[1]+fm[0]*rem[1]**2!=zero
                count+=ma
        assert rec==q
    assert count==120
    print(p,"120 mixed proper-sixth fibres, true a-root fit and full (2,8) no common fourth")
