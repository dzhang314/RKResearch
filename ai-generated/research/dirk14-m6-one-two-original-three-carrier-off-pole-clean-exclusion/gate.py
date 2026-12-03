#!/usr/bin/env python3
"""The weak clean keeps a separate S(zeta) receiver term."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import prod
from os import environ,pathsep
from pathlib import Path
from subprocess import run
from sys import argv
here=Path(__file__).resolve().parent
roots=tuple(Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
direct=len(argv)==2 and argv[1]=="direct"
assert direct or len(argv)==1


def ev_newton(points,x):
    t,a=map(list,zip(*points))
    for j in range(1,len(t)):
        for k in range(len(t)-1,j-1,-1):
            a[k]=(a[k]-a[k-1])/(t[k]-t[k-j])
    u=a[-1]
    for k in range(len(t)-2,-1,-1):
        u=u*(x-t[k])+a[k]
    return u


def L(ts,x):
    return prod((x-t for t in ts),start=F(1))


def d(ts,x):
    return L([t for t in ts if t!=x],x)


for n,r in ((3,1),(4,1),(5,1),(4,2),(5,2),(6,2)):
    ts=list(map(F,[-2,-1,2,3,4,6][:n]))
    w=F(7); new=ts+[w]
    W=lambda x:(x+F(3,5))*(x*x+2)
    f=lambda x:sum(F(j-3,2+j)*x**j for j in range(n-r))
    sites=[(t,W(t)*f(t)/t) for t in ts]
    if direct:
        S=lambda x:ev_newton(sites,x)
        q_at_w=ev_newton([(t,f(t)) for t in ts],w)
    else:
        S=lambda x:sum(y*prod((x-u)/(t-u) for u in ts if u!=t)
                         for t,y in sites)
        q_at_w=f(w)
    for zeta,delta in product((ts[1],w,F(5,7)),(F(0),F(-7,11))):
        A=F(3,17)
        B=F(0) if r==1 else F(-4,13)
        E=F(5,9)
        left=sum(t*S(t)*((A+B*t)*(t-w)+delta)/(W(t)*d(new,t)) for t in new)+E*S(zeta)
        right=delta*(w*S(w)-W(w)*q_at_w)/(W(w)*L(ts,w))+E*S(zeta)
        assert left==right and E*S(zeta)
        # Direct new-pure Cauchy stencil: same fitting functional,
        # but the old denominator is multiplied by (t-w).
        left=sum(t*S(t)*((A+B*t)*(t-w)+delta)/
                    (W(t)*(t-w)*d(ts,t)) for t in ts)+E*S(zeta)
        right=-delta*q_at_w/L(ts,w)+E*S(zeta)
        assert left==right
print("All six paid dimensions: the literal S(zeta) term survives fresh weighted and pure Cauchy fits, even at w=zeta.")

deps=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
for folder in ("dirk14-m6-one-two-original-three-carrier-off-pole-charged-exclusion",
               "dirk14-m6-one-two-live-bw-saturated-invariant-proper-headless-late-pure-after-repeat-exclusion"):
    pin=deps[folder]
    p=next(r/folder for r in roots if (r/folder/"SHA256SUMS").is_file() and
           sha256((r/folder/"SHA256SUMS").read_bytes()).hexdigest()==pin)
    out=run(["bash","replay.sh",*argv[1:]],check=True,cwd=p,capture_output=True).stdout
    assert out==(p/"replay.txt").read_bytes()
    print(f"Canonical previous exact fit/shift receipt: {folder}")
