#!/usr/bin/env python3
"""Independent exact check of the missing-core chronological cubic."""
from itertools import permutations
from math import prod
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
from sys import argv,path
key="dirk14-m6-one-two-live-bw-nonlocal-unsaturated-escaping-four-earlier-exclusion"
here=Path(__file__).resolve().parent
pin=next(x.split("\t")[1] for x in (here/"PINNED.tsv").read_text().splitlines() if x.split("\t")[0]==key)
dir=next(Path(root).resolve()/key for root in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
         if (Path(root)/key/"SHA256SUMS").is_file()
         and sha256((Path(root)/key/"SHA256SUMS").read_bytes()).hexdigest()==pin)
path.insert(0,str(dir))
from fixed import Fixed,PRIMES
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
for p in PRIMES:
    C=Fixed(p,direct)
    out=[1]*6
    count=0
    for sigma in C.roots:
        ts,P,T,S,F=C.context(sigma)
        for theta in ts:
            fs=tuple(t for t in ts if t!=theta)
            W=C.hull(fs)
            O=C.interp(fs,[T[t]*C.inv(C.ev(F,t))%p for t in fs])
            assert len(O)==4
            q0=-C.ev(O,0)*C.inv(C.ev(W,0))%p
            qt=(T[theta]*C.inv(C.ev(F,theta))-C.ev(O,theta))*C.inv(C.ev(W,theta))%p
            os=C.ev(O,sigma); ws=C.ev(W,sigma)
            if direct:
                def Qrow(t):
                    return [(1-t*C.inv(theta))*q0*int(k==0)+t*C.inv(theta)*qt*pow(theta,k,p)
                            for k in range(3)]
                Prow=[os*pow(sigma,k,p)+ws*v for k,v in enumerate(Qrow(sigma))]
                def det(x):
                    a=([1,x,x*x],Qrow(x),Prow)
                    return sum((-1)**sum(z[i]>z[j] for i in range(3) for j in range(i+1,3))*
                                prod(a[j][z[j]] for j in range(3))
                                for z in permutations(range(3)))%p
                c=C.interp(tuple(range(4)),[det(x) for x in range(4)])
                assert len(c)==4
                J=-theta*c[3]%p
                assert c==C.scale(C.hull((0,sigma,theta)),c[3])
            else:
                J=(os*((theta-sigma)*qt+sigma*q0)+ws*theta*q0*qt)%p
            v=[O[3],os,q0,qt,C.ev(O,theta),J]
            assert all(x%p for x in v)
            out=[a*b%p for a,b in zip(out,v)]
            count+=1
    assert count==30
    print(f"{p}: {count} fixed proper pairs, leading/origin/calibration/chronological products {out}.")
