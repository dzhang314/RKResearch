#!/usr/bin/env python3
"""Exact real neutral-third clock norms with constant reduced denominator."""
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
for p in (1361,202751):
    assert p in PRIMES
    assert p%6!=0 and p%10!=0
    C=Fixed(p,direct)
    for i,d in enumerate(D):
        assert C.ev(D,i)==C.ev(D,1-i)
    count=0; dn=1; nn=1
    def compose(f,g):
        v=[]
        for d in reversed(f):
            v=C.add(C.mul(v,g),[d])
        return v
    for target in C.roots:
        z=(1-target)%p
        if direct:
            s=6*z*C.inv(5)%p; e=3*z*z*C.inv(10)%p
            H=[e,-s,1]
            A=[0,1]; B=[s,-1]
            def norm(inpoly):
                a=C.rem(inpoly,H)+[0,0]
                return (a[0]*a[0]+s*a[0]*a[1]+e*a[1]*a[1])%p
            AA=C.mul(C.mul(A,A),C.mul(A,C.sub(C.scale(B,2),A)))
            BB=C.mul(C.mul(B,B),C.mul(B,C.sub(C.scale(A,2),B)))
            d=norm(D)
        else:
            def co(x):return x if isinstance(x,tuple) else (x,0)
            def add(x,y):
                a,b=co(x);c,d=co(y)
                return (a+c)%p,(b+d)%p
            def neg(x):
                a,b=co(x);return (-a)%p,(-b)%p
            def sub(x,y):return add(x,neg(y))
            def mul(x,y):
                a,b=co(x);c,d=co(y)
                return (a*c+6*b*d)%p,(a*d+b*c)%p
            def poly(f,x):
                a=(0,0)
                for t in reversed(f):a=add(mul(a,x),t)
                return a
            def norm(x):
                a,b=x
                return (a*a-6*b*b)%p
            A=mul(z,mul((6,1),C.inv(10)))
            B=mul(z,mul((6,-1),C.inv(10)))
            AA=mul(mul(mul(A,A),A),sub(mul(2,B),A))
            BB=mul(mul(mul(B,B),B),sub(mul(2,A),B))
            d=norm(poly(D,A))
        assert d
        dn=dn*d%p
        for J in ((0,target),):
            f=C.hull(tuple(t for t in (0,*C.roots) if t not in J))
            assert len(f)==6 and f[-1]==1
            if direct:
                a=compose(f,C.sub([1],A));b=compose(f,C.sub([1],B))
                n=norm(C.sub(C.mul(C.mul(a,BB),C.sub([1-target],B)),C.mul(C.mul(b,AA),C.sub([1-target],A))))
            else:
                a=poly(f,sub(1,A)); b=poly(f,sub(1,B))
                n=norm(sub(mul(mul(a,BB),sub(1-target,B)),mul(mul(b,AA),sub(1-target,A))))
            assert n,(p,z,J)
            nn=nn*n%p
            count+=1
    assert count==6
    print(f"{p}: {count} proper shared-pole assignments; grid/undivided affine norm products {dn}, {nn}.")
