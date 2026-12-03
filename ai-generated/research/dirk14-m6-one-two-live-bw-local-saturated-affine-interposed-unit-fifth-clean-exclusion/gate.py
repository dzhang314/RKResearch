#!/usr/bin/env python3
"""Exact clean fifth with affine early pure zero."""
from itertools import combinations
from pathlib import Path
from os import environ,pathsep
from hashlib import sha256
from sys import argv,path
key="dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-four-earlier-exclusion"
here=Path(__file__).resolve().parent
digest=next(k.split("\t")[1] for k in (here/"PINNED.tsv").read_text().splitlines() if k.split("\t")[0]==key)
root=next(Path(p).resolve()/key for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
          if (Path(p)/key/"SHA256SUMS").is_file()
          and sha256((Path(p)/key/"SHA256SUMS").read_bytes()).hexdigest()==digest)
path.insert(0,str(root))
from fixed import Fixed, PRIMES, D
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
from math import comb
def resultant(C,a,b):
    p=C.p
    if not direct:
        v=1
        while len(b)>1:
            m,n=len(a)-1,len(b)-1
            c=C.rem(a,b)
            if not c:return 0
            r=len(c)-1
            v=v*(-1 if m*n%2 else 1)*pow(b[-1],m-r,p)%p
            a,b=b,c
        return v*pow(b[0],len(a)-1,p)%p
    m,n=len(a)-1,len(b)-1
    M=[[0]*i+a[::-1]+[0]*(n-i-1) for i in range(n)]
    M.extend([0]*i+b[::-1]+[0]*(m-i-1) for i in range(m))
    val=1
    for j in range(m+n):
        i=next((i for i in range(j,m+n) if M[i][j]%p),None)
        if i is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];val=-val
        d=M[j][j]%p; val=val*d%p
        for i in range(j+1,m+n):
            q=M[i][j]*C.inv(d)%p
            for k in range(j+1,m+n):
                M[i][k]=(M[i][k]-q*M[j][k])%p
    return val
for p in (2591,202751):
    C=Fixed(p,direct)
    roots=tuple(t for t in range(p) if (3*t*t-7*t+3)%p==0)
    assert len(roots)==2 and C.scale(C.hull(roots),3)==[3,-7%p,3]
    num=0; prod=1; leads=[1,1]
    for t in C.roots:
        f=C.hull([x for x in C.roots if x!=t])
        Z=(1-t)%p
        assert Z and len(f)==6 and f[-1]==1
        for r in roots:
            h=(r*r-4*r+1)%p;v=-r*(r+1)%p
            s=v*C.inv(h)%p
            assert s==3*(r+1)*C.inv(5)%p
            vs=(1,r,s)
            assert len(set(vs))==3 and all(vs)
            phi=[C.ip_at([0,r,-(1+r),1],x) for x in vs]
            assert all(phi)
            def fcomp(x):
                if direct:
                    return C.norm([sum(int(f[i])*comb(i,j) for i in range(j,6))*pow(-Z*x,j,p) for j in range(6)])
                out=[]
                for k in reversed(f):out=C.add(C.mul(out,[1,(-Z*x)%p]),[k])
                return out
            FF=[fcomp(x) for x in vs]
            q0,q1,q2=phi
            G=C.add(C.add(C.scale(FF[0],(s-r)*q1*q2),C.scale(FF[1],(1-s)*q0*q2)),C.scale(FF[2],(r-1)*q0*q1))
            J=lambda i:[h*(420//(i+4)),-((1+r)*h+v)*(420//(i+3)),(r*h+(1+r)*v)*(420//(i+2)),-r*v*(420//(i+1))]
            if not direct:
                D0=C.sub(C.mul(J(1),J(3)),C.mul(J(2),J(2)))
            else:
                a,b,c=J(1),J(2),J(3)
                D0=C.norm([sum(a[j]*c[k-j]-b[j]*b[k-j] for j in range(4) if 0<=k-j<4) for k in range(7)])
            assert len(G)==6 and len(D0)==7,(p,t,r)
            d=resultant(C,G,D0)
            assert d,(p,t,r)
            leads[0]=leads[0]*G[-1]%p;leads[1]=leads[1]*D0[-1]%p
            num+=1;prod=prod*d%p
    assert num==12
    print(f"{p}: all {num} fixed fibres; degree 5/6 leads {tuple(leads)}, determinant product {prod}.")
