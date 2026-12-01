#!/usr/bin/env python3
"""Complete fixed split-prime scalar checks for the genuine polar live-zero chart."""
from hashlib import sha256
from math import factorial,isqrt
from functools import reduce
from sys import argv
from flint import nmod_poly,nmod_mat

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
Dfixed=(1,-27,225,-825,1485,-1287,429)
for p in (202751,202987):
    assert p>41 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    P=lambda a=():nmod_poly(list(a),p)
    X,O,Z=P([0,1]),P([1]),P()
    inv=lambda a:pow(int(a)%p,-1,p)
    prod=lambda ls:reduce(lambda a,b:a*b,ls,O)
    def det(A,B,m,n):
        assert A.degree()<=m and B.degree()<=n
        rows=[[int(A[i-j]) if 0<=i-j<=m else 0 for j in range(n)] +
              [int(B[i-j]) if 0<=i-j<=n else 0 for j in range(m)] for i in range(m+n)]
        return ((-1)**(m*n)*int(nmod_mat(rows,p).det()))%p
    def interp(ev,degree):
        if direct:
            ts=list(range(11,12+degree))
            V=nmod_mat([[pow(t,j,p) for j in range(degree+1)] for t in ts],p)
            vals=nmod_mat([[ev(t)] for t in ts],p)
            coeff=V.inv()*vals
            ans=P(int(coeff[j,0]) for j in range(degree+1))
        else:
            ts=list(range(degree+1))
            values=[ev(t) for t in ts]
            ans=Z;card=O
            for t in ts:
                ans+=card*values[0]
                card=card*(X-t)*inv(t+1)
                values=[(b-a)%p for a,b in zip(values,values[1:])]
        assert all(int(ans(t))==ev(t) for t in range(ts[-1]+1,ts[-1]+5))
        return ans

    D=P(Dfixed)*inv(429)
    if direct:
        us=tuple(t for t in range(p) if int(D(t))==0)
    else:
        us=tuple(sorted(int(a) for a,k in D.roots() if k==1))
    assert len(us)==6 and 0 not in us and 1 not in us and {(1-t)%p for t in us}==set(us)
    assert prod(X-u for u in us)==D
    e=prod((X-s)**(s-2) for s in range(3,7))
    assert e.degree()==10 and int(e[10])==1
    H=sha256()
    for u in us:
        d,r=divmod(D,X-u)
        assert r.is_zero() and d.degree()==5 and int(d[5])==1
        assert int(d(0))!=0 and int(d(u))!=0 and all(int(a)!=0 for a in d)
        if direct:assert d==prod(X-v for v in us if v!=u)
        coeff=tuple(map(int,d))
        C0=[prod(j-X for j in range(i+2,7))*(coeff[i]*factorial(i+1)) for i in range(6)]
        C1=[prod(j-X for j in range(i+3,8))*(coeff[i]*factorial(i+2)*inv(2)) for i in range(6)]
        assert all(c.degree()==5-j for L in (C0,C1) for j,c in enumerate(L))
        if direct:
            # Rebuild evaluated normalizations by the two separate *moment*
            # recurrences at neutral lambda sites. Including nonzero v=u.
            def verify_values(t,v):
                m=1;n=1
                b0,b1=coeff[0],coeff[0]
                for j in range(1,6):
                    m=m*v*(j+1)*inv(j+1-t)%p
                    n=n*v*(j+2)*inv(j+2-t)%p
                    b0=(b0+coeff[j]*m)%p
                    b1=(b1+coeff[j]*n)%p
                D0=int(prod(O*(l-t) for l in range(2,7))[0])
                D1=int(prod(O*(l-t) for l in range(3,8))[0])
                assert (b0*D0)%p==sum(int(c(t))*pow(v,i,p) for i,c in enumerate(C0))%p
                assert (b1*D1)%p==sum(int(c(t))*pow(v,i,p) for i,c in enumerate(C1))%p
            for t in range(12,20):
                for v in (u,0,1,2,3,5):verify_values(t,v)
        A=sum((c*pow(u,j,p) for j,c in enumerate(C0)),Z)
        B=sum((c*pow(u,j,p) for j,c in enumerate(C1)),Z)
        assert A.degree()==B.degree()==5 and A.gcd(B).degree()==0
        if direct:assert det(A,B,5,5)!=0
        def F0(t):return P(int(a(t)) for a in C0)
        def F1(t):return P(int(a(t)) for a in C1)
        def resA(t):
            L,R=F0(t),F1(t)
            assert L.degree()==R.degree()==5
            return det(L,R,5,5) if direct else int(L.resultant(R))
        def resB(t):
            L=F0(t);R=L.derivative()
            assert L.degree()==5 and R.degree()==4
            return det(L,R,5,4) if direct else int(L.resultant(R))
        bb0,bb1=interp(resA,25),interp(resB,20)
        assert bb0.degree()==25 and bb1.degree()==20
        B0,r0=divmod(bb0,e);B1,r1=divmod(bb1,e)
        assert r0.is_zero() and r1.is_zero() and B0.degree()==15 and B1.degree()==10
        assert B0.gcd(B1).degree()==0
        if direct:assert det(B0,B1,15,10)!=0
        H.update((repr((u,tuple(map(int,A)),tuple(map(int,B)),
                  tuple(map(int,B0)),tuple(map(int,B1))))+"\n").encode())
    print(p,"six marked (5,5) determinants, six regular (15,10) determinants after exact degree-ten guard",H.hexdigest())
