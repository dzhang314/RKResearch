#!/usr/bin/env python3
"""Independent exact signed shear tests and byte-pinned canonical replay."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from os import environ,pathsep
from pathlib import Path
import subprocess
import sys

def diag(a):
    n=len(a)
    return [[F(a[i] if i==j else 0) for j in range(n)] for i in range(n)]
def mul(A,B):
    return [[sum((x*y for x,y in zip(a,b)),F(0)) for b in zip(*B)] for a in A]
def col(v):return [[x] for x in v]

def test():
    count=0
    for dim in (3,4):
        clocks=(0,1,2,1)[:dim]
        C=diag(clocks)
        for weights in product((F(-3,5),F(0),F(2,7)),repeat=dim):
            if not weights[0] or not any(weights[j] for j in range(dim) if clocks[j]==1):
                continue
            S=diag([1]*dim)
            T=diag([1]*dim)
            x={}
            for k in sorted(set(clocks)):
                ids=[i for i in range(dim) if clocks[i]==k and weights[i]]
                if ids:x[k]=ids[0]
                for j in ids[1:]:
                    i=ids[0]
                    S[j][i]=-weights[j]/weights[i]
                    T[j][i]=-S[j][i]
            assert mul(S,T)==diag([1]*dim)==mul(T,S)
            assert mul(S,C)==mul(C,S)
            assert mul(S,col(weights))==col([weights[i] if x.get(clocks[i])==i else F(0)
                                              for i in range(dim)])
            N=[[F((i+1)**2+2*j,i+j+1) if i>=j else F(0)
                         for j in range(dim)] for i in range(dim)]
            A=mul(mul(S,N),T)
            assert all(not A[i][j] for i in range(dim) for j in range(i+1,dim))
            assert all(A[i][i]==N[i][i] for i in range(dim))
            count+=1
    assert count==60
    print(f"{count} exact supported shear, inverse, clock and causality checks.",flush=True)

def canonical():
    here=Path(__file__).resolve().parent
    roots=[Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
    name="dirk14-m5-offgrid-overlap-complete"
    pin="4ba9df1bc0be67f0d777c07736bd23d9260306d6f034634d130af74147bc14b6"
    parent=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file()
                and sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pin)
    for row in (parent/"SHA256SUMS").read_text().splitlines():
        h,n=row.split(maxsplit=1)
        p=Path(n.removeprefix("*"));assert p.name==str(p)
        assert sha256((parent/p).read_bytes()).hexdigest()==h
    subprocess.run([sys.executable,"-B",str(parent/"replay.py")],check=True)
if __name__=="__main__":
    test()
    canonical()
