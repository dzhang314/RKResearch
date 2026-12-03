#!/usr/bin/env python3
"""Actual unit Cauchy stencil and canonical high sixth scalar parents."""
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from os import environ, pathsep
from pathlib import Path
from subprocess import run
from sys import argv

direct=len(argv)==2 and argv[1]=="direct"
assert direct or len(argv)==1
here=Path(__file__).resolve().parent
roots=tuple(Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))


def poly_m(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,s in enumerate(a):
        for j,t in enumerate(b):
            c[i+j]+=s*t
    return c


def ev(a,t):
    return sum(s*t**i for i,s in enumerate(a))


def interpolate(points):
    t,y=map(list,zip(*points))
    n=len(t)
    if direct:
        for j in range(1,n):
            for k in range(n-1,j-1,-1):
                y[k]=(y[k]-y[k-1])/(t[k]-t[k-j])
        c=[y[-1]]
        for j in range(n-2,-1,-1):
            c=poly_m(c,[-t[j],F(1)])
            c[0]+=y[j]
        return c
    c=[F(0)]*n
    for x,z in points:
        a=[F(1)]
        for s in t:
            if s!=x:
                a=poly_m(a,[-s/(x-s),F(1)/(x-s)])
        c=[v+z*u for v,u in zip(c,a)]
    return c


for rho_seed in (1,3,7):
    ts=list(map(F,[-3,-1,1,4,6]))
    H=[F(1)]
    for t in ts:
        H=poly_m(H,[-t,F(1)])
    rho=lambda t: (t**2+rho_seed)/(1+t**2)
    originalQ=[F(1),F(7,5),F(-2,7),F(1,3)]
    s=interpolate([(t,rho(t)*ev(originalQ,t)/t) for t in ts])+[F(0)]
    V=lambda s: interpolate([(t,sum(a*t**(i+2)/F(i+2) for i,a in enumerate(s))/rho(t)) for t in ts])
    base,free=V(s)[0],V(H)[0]
    assert free
    for physical_delta in (F(0),F(5,17),F(-3,2)):
        adjustment=(physical_delta-base)/free
        s_test=[v+adjustment*h for v,h in zip(s,H)]
        coeff=V(s_test)
        assert coeff[0]==physical_delta*originalQ[0]
        if direct:
            lifted=interpolate([(t,ev(coeff,t)-physical_delta*ev(originalQ,t)) for t in ts])
            assert lifted[0]==0
        bary=sum((sum(a*t**(i+2)/F(i+2) for i,a in enumerate(s_test))
                  -physical_delta*t*ev(s_test,t))/
                     (t*rho(t)*prod(t-u for u in ts if u!=t)) for t in ts)
        assert bary==0
print("Actual inverse zero: exact five-node Cauchy read with zero and signed nonzero pure diagonal.")

for line in (here/"PINNED.tsv").read_text().splitlines()[1:]:
    folder,pin=line.split("\t")
    if "-proper-headless-pure-sixth-" not in folder:
        continue
    p=next(r/folder for r in roots if (r/folder/"SHA256SUMS").is_file() and
           sha256((r/folder/"SHA256SUMS").read_bytes()).hexdigest()==pin)
    out=run(["bash","replay.sh",*argv[1:]],cwd=p,check=True,capture_output=True).stdout
    assert out==(p/"replay.txt").read_bytes()
    print(f"Canonical exact successor scalar endpoint: {folder}")
