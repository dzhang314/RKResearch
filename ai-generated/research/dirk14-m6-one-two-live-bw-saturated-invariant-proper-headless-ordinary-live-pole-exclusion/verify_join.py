#!/usr/bin/env python3
"""Exact low-silent third comparison with parent replay."""
from fractions import Fraction as Q
from pathlib import Path
from os import environ,pathsep
from sys import argv
from subprocess import check_output
from hashlib import sha256
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
data=dict(x.split("\t") for x in (here/"PINNED.tsv").read_text().splitlines()[1:])
n="dirk14-m6-one-two-live-bw-saturated-invariant-no-headed-pole-exclusion"
roots=environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)
p=next(Path(r).resolve()/n for r in roots if (Path(r)/n/"SHA256SUMS").is_file()
       and sha256((Path(r)/n/"SHA256SUMS").read_bytes()).hexdigest()==data[n])
got=check_output(["bash",str(p/"replay.sh"),*argv[1:]],cwd=p)
assert got==(p/"replay.txt").read_bytes()
print(n,sha256(got).hexdigest())
def I(a): return [Q(0)]+[u/(j+1) for j,u in enumerate(a)]
def ev(a,x):
    q=Q(0)
    for u in reversed(a): q=q*x+u
    return q
count=0
for s,t in ((Q(1),Q(3)),(Q(-2),Q(5)),(Q(3,2),Q(7,3)),(Q(-2),Q(-3)),(Q(10),Q(-3,7))):
    p0=[Q(0),s*t,-(s+t),Q(1)]
    phi=I(p0);psi=I([Q(0)]+p0)
    rs,rt=ev(psi,s)/ev(phi,s),ev(psi,t)/ev(phi,t)
    for x in map(Q,range(-4,5)):
        if direct:
            ell=rs+(x-s)*(rt-rs)/(t-s)
        else:
            ell=(s*t*(s+t)-6*(s-t)**2*x)/(5*(2*t-s)*(2*s-t))
        left=ev(psi,x)-ell*ev(phi,x)
        right=-x*x*(x-s)*(x-t)*(x*(s*s+t*t-4*s*t)+s*t*(s+t))/(10*(2*t-s)*(2*s-t))
        assert left==right
        count+=1
ss,pp,z=Q(6,5),Q(3,10),Q(1)
f=I([Q(0),pp,-ss,Q(1)])
g=I([Q(0),Q(0),pp,-ss,Q(1)])
assert ev(f,z)==ev(g,z)==0
assert z*(ss*ss-6*pp)+pp*ss==0
print("Low-silent third: exact factor at",count,"signed evaluation places, with both primitives zero in the normalized exception.")

