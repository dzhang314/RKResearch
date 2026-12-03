#!/usr/bin/env python3
"""Exact opposite-pair projection on the actual retained triangular rows."""
from fractions import Fraction as F
from hashlib import sha256
from os import environ, pathsep
from pathlib import Path
from subprocess import run
from sys import argv
here=Path(__file__).resolve().parent
roots=tuple(Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
direct=len(argv)==2 and argv[1]=="direct"
assert direct or len(argv)==1


def mul(M,x):
    return [sum(a*b for a,b in zip(r,x)) for r in M]


for i,j,u in ((0,2,F(7,3)),(1,4,F(-3,5)),(2,3,F(4,9))):
    n=5
    keep=[k for k in range(n) if k!=i]
    d=[u if k==i else -u if k==j else F(0) for k in range(n)]
    b=list(map(F,(-1,2,-3,5,7)))
    w=list(map(F,(4,0,1,-3,7)))
    x=list(map(F,(7,1,-2,5,4)))
    w[j]=w[i]
    x[j]=x[i]
    N=[[F((r+1)**2-2*c,7) if r>=c else F(0) for c in range(n)] for r in range(n)]
    if direct:
        pv=lambda v:[v[r]-v[i]*d[r]/d[i] for r in keep]
        ins=lambda v:[F(0) if r==i else v[keep.index(r)] for r in range(n)]
        cols=[pv(mul(N,ins([F(k==l) for k in range(n-1)]))) for l in range(n-1)]
        T=list(map(list,zip(*cols)))
    else:
        pv=lambda v:[v[r]+(v[i] if r==j else 0) for r in keep]
        T=[[N[r][c]+(N[i][c] if r==j else 0) for c in keep] for r in keep]
    assert all(T[r][c] == 0 for r in range(n-1) for c in range(r+1,n-1))
    assert [T[k][k] for k in range(n-1)] == [N[r][r] for r in keep]
    assert pv(d) == [0]*(n-1)
    beta=pv(b)
    assert pv([z*v for z,v in zip(w,b)])==[w[r]*z for r,z in zip(keep,beta)]
    delta=pv(mul(N,d))
    for k in (0,1,3,5,6):
        raw=[z*t**k for z,t in zip(b,x)]
        result=mul(T,pv(raw))
        assert pv(raw)==[z*x[r]**k for r,z in zip(keep,beta)]
        assert result==[a-raw[i]*c/d[i] for a,c in zip(pv(mul(N,raw)),delta)]
print("Three opposite-pair fixtures: original diagonals, pointwise head multiplier, and exact projected advance verified.")

folder="dirk14-m6-one-two-original-saturated-complete"
lines=(here/"PINNED.tsv").read_text().splitlines()[1:]
pin=dict(line.split("\t") for line in lines)[folder]
p=next(r/folder for r in roots if (r/folder/"SHA256SUMS").is_file() and
       sha256((r/folder/"SHA256SUMS").read_bytes()).hexdigest()==pin)
out=run(["bash","replay.sh",*argv[1:]],check=True,cwd=p,capture_output=True).stdout
assert out==(p/"replay.txt").read_bytes()
print("The full original saturated parent and its seven reverse endpoint receipts byte-match.")
print("Remaining original (1,2) geometry: f5=3 escaping with exactly three physical local cubic carriers.")
