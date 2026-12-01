#!/usr/bin/env python3
"""Saturated opposite grade-six formal cardinal versus the true fourth."""
from itertools import permutations
from math import isqrt
from sys import argv
from flint import nmod_poly

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    P=lambda co=():nmod_poly(list(co),p)
    X,one,zero=P((0,1)),P((1,)),P()
    Dp=P(D)
    inv=lambda t:pow(int(t)%p,-1,p)
    def value(f,a):return int(f(a))%p
    def I(f):return P([0]+[int(t)*inv(i+1) for i,t in enumerate(f.coeffs())])
    grid=tuple(i for i in range(p) if value(Dp,i)==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    assert {(1-i)%p for i in grid}==set(grid)
    rec=P((429,))
    for i in grid: rec*=X-i
    assert rec==Dp and Dp.compose(1-X)==Dp
    der=Dp.derivative()
    C={}
    for t in grid:
        q,rem=divmod(Dp,X-t)
        assert rem.is_zero() and value(der,t)
        ci=value(I(X*(X-1)*q),1)
        C[t]=t*(t-1)*inv(ci)%p
        assert C[t]
    def fit(rows,vals):
        out=zero
        for t,w in zip(rows,vals):
            b=one
            for u in rows:
                if u!=t:b*= (X-u)*inv(t-u)
            out+=b*w
        assert out.degree()<len(rows) and [value(out,t) for t in rows]==list(vals)
        if direct:
            arr=list(vals)
            for j in range(1,len(rows)):
                for i in reversed(range(j,len(rows))):
                    arr[i]=(arr[i]-arr[i-1])*inv(rows[i]-rows[i-j])%p
            out2=zero
            for i in reversed(range(len(rows))):out2=out2*(X-rows[i])+arr[i]
            assert out2==out
        return out
    def det(A):
        n=len(A);d=1
        for i in range(n):
            j=next((k for k in range(i,n) if A[k][i]%p),None)
            if j is None:return 0
            if j!=i:A[i],A[j]=A[j],A[i];d=-d
            v=A[i][i];d=d*v%p
            for j in range(i+1,n):
                t=A[j][i]*inv(v)%p
                for k in range(i+1,n): A[j][k]=(A[j][k]-t*A[i][k])%p
        return d
    def padded(f,g,m,n):
        C=[[int(f[i-j]) if 0<=i-j<=m else 0 for i in range(m+n)] for j in range(n)]
        C+=[[int(g[i-j]) if 0<=i-j<=n else 0 for i in range(m+n)] for j in range(m)]
        return det([list(a) for a in zip(*C)])

    c=0
    for a,b in permutations(grid,2):
        h=(a*a+b*b-4*a*b)%p
        assert h and a*b*(a+b)%p
        z=-a*b*(a+b)*inv(h)%p
        assert z and z not in grid
        p3=X*(X-a)*(X-b);p4=(X-z)*p3;ph=I(p3)
        assert all(value(ph,t) for t in (a,b,z))
        q=I(X*p3)
        e1=(value(q,b)*inv(value(ph,b))-value(q,a)*inv(value(ph,a)))*inv(b-a)%p
        e0=(value(q,a)*inv(value(ph,a))-a*e1)%p
        le=P((e0,e1))
        assert all((value(q,t)-value(ph,t)*value(le,t))%p==0 for t in (a,b,z))
        missing=tuple(t for t in grid if t not in (a,b))
        W=one
        for d in missing:W*=X-d
        assert len(missing)==4 and value(W,z)
        for r in (a,b):
            v=(1-r)%p
            Dv,rem=divmod(Dp,X-v);assert rem.is_zero()
            card=X*Dv*inv(v*value(der,v))
            assert value(card,v)==1 and value(card,0)==0
            assert all(value(card,g)==0 for g in grid if g!=v)
            ip=I(card)
            # Independent forward-coordinate reflection.
            if direct:
                Dr,r0=divmod(Dp,X-r);assert r0.is_zero()
                fr=X*Dr*inv(r*value(der,r))
                rr=fr-value(fr,1)*Dp
                assert card.compose(1-X)==rr
                J=I(rr)
                assert all(value(ip,1-d)==(value(J,1)-value(J,d))%p for d in missing)
            q0vals=[C[d]*inv(value(ip,1-d))%p for d in missing]
            Q0=fit(missing,q0vals)
            Q1=fit(missing,[d*t%p for d,t in zip(missing,q0vals)])
            assert value(Q0,z)
            theta=value(Q1,z)*inv(value(Q0,z))%p
            assert theta!=z and theta not in missing
            B=Q1-theta*Q0
            f,rem=divmod(B,X-z)
            assert rem.is_zero() and f.degree()==2 and f[2]!=0
            U=W*(value(ph,z)*(z-theta)%p)
            V=(X-theta)*value(W,z)
            E=p4*(I(ph)*V*V-U*V*(X-le))+(U-ph*V)*(I(p4)*V-U*(le-z))
            g,rem=divmod(E,(X-z)**2)
            assert rem.is_zero() and g.degree()==8 and g[8]!=0
            assert f.gcd(g).degree()==0
            if direct:
                assert padded(f,g,2,8)
                ff=f*inv(f[2]);gg=g%ff
                A,B0=int(gg[0]),int(gg[1])
                assert (A*A-int(ff[1])*A*B0+int(ff[0])*B0*B0)%p
            c+=1
    assert c==60
    print(p,"60 exact saturated opposite hulls; pole determined, full (2,8) fourth determinant nonzero")
