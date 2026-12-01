#!/usr/bin/env python3
"""Exact fixed proper Lobatto affine determinant, with two independent routes."""
from hashlib import sha256
from itertools import combinations
from math import isqrt
from sys import argv

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and D[-1]%p and all(p%i for i in range(2,isqrt(p)+1))
    def ev(f,x):
        ans=0
        for a in f[::-1]:ans=(ans*x+a)%p
        return ans
    def mul(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
        return tuple(c)
    roots=tuple(i for i in range(p) if ev(D,i)==0)
    assert len(roots)==6 and 0 not in roots and 1 not in roots and set(roots)=={1-r if r<=1 else p+1-r for r in roots}
    full=(429,)
    for d in roots:full=mul(full,(-d,1))
    assert full==tuple(x%p for x in D)
    DD=tuple(j*D[j] for j in range(1,7))
    V={}
    for d in roots:
        if direct:
            Q=(429,)
            for t in roots:
                if t!=d:Q=mul(Q,(-t,1))
        else:
            Q=[0]*6
            t=D[-1]
            for j in range(5,-1,-1):
                Q[j]=t%p
                t=D[j]+d*t
            assert t%p==0
            Q=tuple(Q)
        assert mul(Q,(-d,1))==full
        # Full Lobatto cardinal is x(x-1)Q/[d(d-1) D′(d)].
        f=mul((0,-1,1),Q)
        i=sum(x*pow(j+1,-1,p) for j,x in enumerate(f))%p
        Dp=ev(DD,d)
        assert Dp!=0 and i!=0
        if direct:
            m=i*pow(d*(d-1)*Dp,-1,p)%p
            V[d]=d*d*(1-d)*(1-d)*m*Dp%p
        else:
            V[d]=d*(d-1)*i%p
    def amat(a,b,c):
        M=[[1,x,V[x]] for x in (a,b,c)]
        v=1
        for j in range(3):
            row=next((i for i in range(j,3) if M[i][j]%p),None)
            if row is None:return 0
            if row!=j:M[row],M[j]=M[j],M[row];v=-v
            u=M[j][j]%p;v=v*u%p
            for i in range(j+1,3):
                q=M[i][j]*pow(u,-1,p)%p
                for k in range(j+1,3):M[i][k]=(M[i][k]-q*M[j][k])%p
        return v
    prod=1;stream=[]
    for a,b,c in combinations(roots,3):
        r=amat(a,b,c) if direct else ((b-a)*(V[c]-V[a])-(c-a)*(V[b]-V[a]))%p
        assert r
        prod=prod*r%p
        stream.append(r)
    assert len(stream)==20
    print(p,"20 nonzero fixed three-point determinants",prod,sha256(repr(tuple(stream)).encode()).hexdigest())
