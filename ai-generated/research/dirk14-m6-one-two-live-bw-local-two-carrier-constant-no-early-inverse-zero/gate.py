#!/usr/bin/env python3
"""Exact charged inverse zero: polynomial scale and fixed-placement checks."""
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
from math import comb, prod

def result(C, a, b):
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
    M=[]
    for i in range(n): M.append([0]*i+list(reversed(a))+[0]*(n-i-1))
    for i in range(m): M.append([0]*i+list(reversed(b))+[0]*(m-i-1))
    v=1
    for i in range(m+n):
        js=[j for j in range(i,m+n) if M[j][i]%p]
        if not js:return 0
        j=js[0]
        if j!=i:M[i],M[j]=M[j],M[i];v=-v
        pivot=M[i][i]%p
        v=v*pivot%p
        for j in range(i+1,m+n):
            q=M[j][i]*C.inv(pivot)%p
            for k in range(i+1,m+n):M[j][k]=(M[j][k]-q*M[i][k])%p
    return v

for p in (2591, 202751):
    C=Fixed(p,direct)
    ratios=tuple(t for t in range(p) if (3*t*t-7*t+3)%p==0)
    assert len(ratios)==2
    assert C.scale(C.hull(ratios),3)==[3,-7%p,3]
    grid=(*C.roots,1)
    guards=1
    seeds=[]
    for r in ratios:
        z=3*(r+1)*C.inv(5)%p
        v=(1,r,z)
        assert len(set(v))==3 and all(v)
        assert (r*(r+1)+z*(r*r-4*r+1))%p==0
        phi=[C.ip_at([0,r,-(1+r),1],e) for e in v]
        psi=[C.ip_at([0,0,r,-(1+r),1],e) for e in v]
        assert all(phi)
        Fld=((2*r-1)*(2-r))%p
        assert Fld
        L=[r*(r+1)*C.inv(5*Fld)%p,-6*(1-r)**2*C.inv(5*Fld)%p]
        assert L[0]==z
        assert all((phi[i]*C.ev(L,v[i])-psi[i])%p==0 for i in range(3))
        guards=guards*prod(v)*prod(phi)*Fld%p
        for i,vi in enumerate(v):
            for Z in grid:
                A=Z*C.inv(vi)%p
                for j,vj in enumerate(v):
                    if j==i:continue
                    x=A*vj%p
                    k=x*(1-x)*C.ev(D,x)%p
                    assert k,(p,r,i,Z,j,x)
                    guards=guards*k%p
        seeds.append((r,v,phi))
    assert guards
    print(f"{p}: two complete ratio roots {ratios}; literal clock/primitive guards product {guards}.")
    for h in (2,3):
        n=0
        N=0
        Res=1
        Mark=1
        for r,v,phi in seeds:
            for J in combinations((0,*C.roots),h):
                f=C.hull(tuple(t for t in (0,*C.roots) if t not in J))
                assert len(f)==8-h and f[-1]%p==1
                def clock(f,s):
                    if direct:
                        return C.norm([sum(f[k]*comb(k,j) for k in range(j,len(f)))*pow(-s,j,p)
                                       for j in range(len(f))])
                    g=[]
                    for k in reversed(f):g=C.add(C.mul(g,[1,-s]),[k])
                    return g
                F=[clock(f,u) for u in v]
                a=C.sub(C.scale(F[0],phi[1]),C.scale(F[1],phi[0]))
                b=C.sub(C.scale(F[0],phi[2]),C.scale(F[2],phi[0]))
                assert len(a)==len(b)==8-h,(p,h,r,J,a,b)
                d=result(C,a,b)
                assert d,(p,h,r,J)
                n+=1
                Res=Res*d%p
                for i,vi in enumerate(v):
                    j,k=tuple(t for t in range(3) if t!=i)
                    for Z in grid:
                        A=Z*C.inv(vi)%p
                        if direct:
                            d=(phi[k]*C.ev(f,(1-A*v[j])%p)-phi[j]*C.ev(f,(1-A*v[k])%p))%p
                        else:
                            c=C.sub(C.scale(F[j],phi[k]),C.scale(F[k],phi[j]))
                            d=C.ev(c,A)
                        assert d,(p,h,r,J,i,Z)
                        N+=1
                        Mark=Mark*d%p
        assert (n,N)==((42,882) if h==2 else (70,1470))
        print(f"  h={h}: {n} degree-{7-h} scale pairs, {N} fixed placements; determinant products {Res}, {Mark}.")
