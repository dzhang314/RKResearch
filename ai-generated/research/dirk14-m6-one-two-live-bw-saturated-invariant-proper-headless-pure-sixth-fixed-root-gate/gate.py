#!/usr/bin/env python3
"""Fixed quartic/quintic moment determinants, and exact sextic ODE."""
from hashlib import sha256
from itertools import combinations
from math import factorial,prod,isqrt
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
D=[1,-27,225,-825,1485,-1287,429]
for i in range(6):
    if direct:
        assert (i+1)*(i+2)*D[i+1]==(i-6)*(i+9)*D[i]
    else:
        p0=D[i]*(i+1)
        assert (i+1)*(i+2)*D[i+1]-(i-6)*(i+9)*p0//(i+1)==0
    # For every lambda, C_i carries one extra factor (i+2-lambda).
    for l in range(-2,8):
        ci=lambda j:D[j]*factorial(j+1)*prod(r-l for r in range(j+2,8))
        assert (i+1)*(i+2-l)*ci(i+1)==(i-6)*(i+9)*ci(i)
print("Fixed sextic: exact six differential coefficient identities; nonzero top, only repeated points 0/1 allowed.")
for p in (202751,202987):
    assert all(p%m for m in range(2,isqrt(p)+1))
    def trim(a):
        a=[u%p for u in a]
        while a and not a[-1]:a.pop()
        return a
    def ev(a,x):
        z=0
        for v in reversed(a):z=(z*x+v)%p
        return z
    def mull(a,b):
        if not a or not b:return []
        z=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):z[i+j]=(z[i+j]+x*y)%p
        return trim(z)
    def add(a,b):
        z=[0]*max(len(a),len(b))
        for i,x in enumerate(a):z[i]=(z[i]+x)%p
        for i,x in enumerate(b):z[i]=(z[i]+x)%p
        return trim(z)
    def scl(a,b):return trim([v*b for v in a])
    def divis(a,b):
        z=trim(a);q=[0]*max(0,len(z)-len(b)+1)
        while len(z)>=len(b):
            i=len(z)-len(b);k=z[-1]*pow(b[-1],-1,p)%p;q[i]=k
            z=add(z,[0]*i+scl(b,-k))
        return trim(q),z
    def pprod(items):
        z=[1]
        for a in items:z=mull(z,a)
        return z
    dd=scl(D,pow(429,-1,p))
    if not direct:
        from flint import nmod_poly
        N=lambda z:nmod_poly(z,p)
        roots=tuple(sorted(int(x) for x,k in N(dd).roots() if k==1))
    else: roots=tuple(x for x in range(p) if not ev(dd,x))
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    assert pprod([[-x,1] for x in roots])==dd and {(1-t)%p for t in roots}==set(roots)
    def det(A,B,m,n):
        if not direct:return int(N(A).resultant(N(B)))%p
        C=[[A[i-j] if 0<=i-j<len(A) else 0 for j in range(n)]+
           [B[i-j] if 0<=i-j<len(B) else 0 for j in range(m)] for i in range(m+n)]
        out=(-1)**(m*n)
        for i in range(m+n):
            j=next((j for j in range(i,m+n) if C[j][i]%p),None)
            if j is None:return 0
            if i!=j:C[i],C[j]=C[j],C[i];out=-out
            pivot=C[i][i]%p
            out=out*pivot%p
            inv=pow(pivot,-1,p)
            for j in range(i+1,m+n):
                k=C[j][i]*inv%p
                if k:
                    for h in range(i+1,m+n):C[j][h]=(C[j][h]-k*C[i][h])%p
        return out%p
    def interpol(fun,deg):
        if direct:
            ts=list(range(11,12+deg))
            mat=[[pow(x,j,p) for j in range(deg+1)]+[fun(x)] for x in ts]
            for i in range(deg+1):
                j=next(j for j in range(i,deg+1) if mat[j][i]%p)
                mat[i],mat[j]=mat[j],mat[i];inv=pow(mat[i][i]%p,-1,p)
                mat[i]=[x*inv%p for x in mat[i]]
                for j in range(deg+1):
                    if i!=j:
                        k=mat[j][i]
                        if k:mat[j]=[(x-k*y)%p for x,y in zip(mat[j],mat[i])]
            a=trim([r[-1] for r in mat])
        else:
            ts=list(range(deg+1))
            vals=[fun(t) for t in ts];v=N([0]);basis=N([1]);x=N([0,1])
            for t in ts:
                v+=basis*vals[0]
                basis=basis*(x-t)*pow(t+1,-1,p)
                vals=[(b-a)%p for a,b in zip(vals,vals[1:])]
            a=list(map(int,v))
        assert all(ev(a,x)==fun(x) for x in range(ts[-1]+1,ts[-1]+4))
        return a
    for s in (1,2):
        d=6-s
        e=pprod([[-j,1] for j in range(3,d+2) for _ in range(j-2)])
        qA=d*(d+1)//2;qB=d*(d-1)//2
        marks=reg=0;H=sha256()
        for js in combinations(roots,s):
            if direct:f=pprod([[-t,1] for t in roots if t not in js])
            else:
                ff,r=divmod(N(dd),N(pprod([[-t,1] for t in js])))
                assert r.is_zero();f=list(map(int,ff))
            assert len(f)==d+1 and f[-1]==1 and all(f)
            def eval_F(l,offset):
                if not direct:
                    return [f[i]*(factorial(i+1+offset)//factorial(1+offset))*prod(j-l for j in range(i+2+offset,d+2+offset))%p for i in range(d+1)]
                ls=[0]*(d+1)
                ls[-1]=f[d]*(factorial(d+1+offset)//factorial(1+offset))%p
                fac=1
                for i in range(d-1,-1,-1):
                    fac=fac*(i+2+offset-l)%p
                    ls[i]=f[i]*(factorial(i+1+offset)//factorial(1+offset))*fac%p
                return ls
            for v in js:
                A=interpol(lambda l:ev(eval_F(l,0),v),d)
                B=interpol(lambda l:ev(eval_F(l,1),v),d)
                assert len(A)==len(B)==d+1 and det(A,B,d,d)
                H.update(repr((v,A,B)).encode());marks+=1
            def ea(l):return det(eval_F(l,0),eval_F(l,1),d,d)
            def eb(l):
                L=eval_F(l,0);return det(L,[j*L[j]%p for j in range(1,d+1)],d,d-1)
            rawA,rawB=interpol(ea,d*d),interpol(eb,d*(d-1))
            assert len(rawA)==d*d+1 and len(rawB)==d*(d-1)+1
            if direct:
                A,rA=divis(rawA,e);B,rB=divis(rawB,e)
                assert not rA and not rB
            else:
                AA,rA=divmod(N(rawA),N(e));BB,rB=divmod(N(rawB),N(e))
                assert rA.is_zero() and rB.is_zero()
                A=list(map(int,AA));B=list(map(int,BB))
            assert len(A)==qA+1 and len(B)==qB+1 and det(A,B,qA,qB)
            H.update(repr((js,A,B)).encode());reg+=1
        assert (marks,reg)==((6,6) if d==5 else (30,15))
        print(p,d,"complete marked/regular determinants",marks,reg,"proper leads",qA,qB,H.hexdigest())

