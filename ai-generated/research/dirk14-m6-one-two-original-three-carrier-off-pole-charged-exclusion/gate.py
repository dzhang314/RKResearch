#!/usr/bin/env python3
"""Exact proportional-row commutator and two-amplitude forward tap checks."""
from fractions import Fraction as F
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from subprocess import run
from sys import argv
here=Path(__file__).resolve().parent
roots=tuple(Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
direct=len(argv)==2 and argv[1]=="direct"
assert direct or len(argv)==1


def app(T,v):
    return [sum(t*x for t,x in zip(row,v)) for row in T]


def diag(x,v):
    return [a*b for a,b in zip(x,v)]


for bg, tap0, beta2, hv in ((F(3,7),F(7,2),F(-4,3),F(13)),
                            (F(-5,3),F(2,7),F(4,11),F(-2)),
                            (F(7,5),F(-1,9),F(-3,7),F(2,7))):
    x=[F(0),F(3),F(1,5),F(3),F(-2)]
    bs=[F(8),bg,F(3,4),beta2,F(7)]
    T=[[F(0)]*5 for _ in range(5)]
    T[4][1]=tap0
    T[4][3]=-tap0*bg/beta2
    T[4][2]=F(3,2)
    g=[F(0),bg*hv,F(0),beta2*hv,F(2)]
    if direct:
        Tg=app(T,g)
        C=[a-b-c for a,b,c in zip(diag(x,Tg),app(T,diag(x,g)),app(T,Tg))]
        assert Tg==[0]*5 and C==[0]*5
    else:
        coeff=T[4][1]*bg+T[4][3]*beta2
        assert coeff==0
        assert (x[4]-x[1])*coeff*hv==0
    assert T[4][1] and T[4][3]
    assert bg+beta2
print("Exact zero summed causal tap, with both original strict taps nonzero and matched interpositions retained.")

for e in (0,1):
    v=F(2,3)
    beta=list(map(F,(4,-7,8,3)))
    rho=[F(1),F(-4),F(1),F(-4)]
    eta=[a*b for a,b in zip(beta,rho)]
    taps=[F(3,7),F(1,5),F(-2,3),F(5,11)]
    C1=sum(a*b*v for a,b in zip(taps,beta))
    C2=sum(a*b*v**e for a,b in zip(taps,eta))
    E=C1-C2*v**(1-e)/rho[0]
    assert E
    for S,Q in ((F(0),F(1)),(F(1),F(0)),(F(-5,3),F(11,2))):
        if direct:
            hits=[t*(b*v*S-h*v**e*Q) for t,b,h in zip(taps,beta,eta)]
            found=sum(hits)
        else:
            found=0
            for r in set(rho):
                bsum=sum(t*b for t,b,s in zip(taps,beta,rho) if s==r)
                found+=bsum*(v*S-r*v**e*Q)
        assert found==C1*S-C2*Q
print("Two distinct actual ratios at one clock preserve an independent direct S(v) debit.")

folder="dirk14-m6-one-two-original-saturated-complete"
pin=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])[folder]
p=next(r/folder for r in roots if (r/folder/"SHA256SUMS").is_file() and
       sha256((r/folder/"SHA256SUMS").read_bytes()).hexdigest()==pin)
out=run(["bash","replay.sh",*argv[1:]],check=True,cwd=p,capture_output=True).stdout
assert out==(p/"replay.txt").read_bytes()
print("All seven canonical reverse endpoints byte-match; off-pole charged three-carrier group excluded.")
