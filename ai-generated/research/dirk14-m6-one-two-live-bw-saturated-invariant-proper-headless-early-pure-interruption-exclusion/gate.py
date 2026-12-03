#!/usr/bin/env python3
"""Exact weighted cardinal debit with both physical live amplitudes kept."""
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from os import environ, pathsep
from pathlib import Path
from subprocess import run
from sys import argv, executable
direct = len(argv) == 2 and argv[1] == "direct"
assert len(argv) == 1 or direct
here = Path(__file__).resolve().parent
roots = tuple(Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))


def derive_coeff(values):
    # Direct dense affine solves, independent of the product polynomials.
    m = len(values)
    rows = [[t**j for j in range(m)]+[y] for t,y in values]
    for j in range(m):
        h = next(i for i in range(j,m) if rows[i][j])
        rows[j],rows[h] = rows[h],rows[j]
        u = rows[j][j]
        rows[j] = [x/u for x in rows[j]]
        for i in range(m):
            if j != i:
                rows[i] = [a-rows[i][j]*b for a,b in zip(rows[i],rows[j])]
    return [r[-1] for r in rows]


def L(nodes,x):
    return prod((x-t for t in nodes), start=F(1))


def d(nodes,x):
    return L([t for t in nodes if t!=x],x)


for e in (0,1):
    n=4-e
    nodes=list(map(F,[-1,2,4,6][:n]))
    pi,v2,w=map(F,[7,3,9])
    assert len(nodes)+2<=6
    for seed in (-3,2,5):
        variate=lambda t: F(t*t+seed*seed)
        Z=lambda t:t**e*(t-pi)
        W=lambda t:variate(t)*Z(t)
        Q=lambda t:sum(F(seed+j)*t**j for j in range(n-1))
        S=lambda t:W(t)*Q(t)/t
        vals=[(t,Q(t)) for t in nodes]
        C=F(13,7)
        Delta=F(seed,11)
        for repeat in (6,7):
            v=nodes[1] if repeat==6 else v2
            subjects=nodes+[w] if repeat==6 else nodes+[v,w]
            Cw=Delta/(W(w)*d(subjects,w))
            Sv=S(v) if repeat==6 else F(seed,13)
            Sw=F(seed-2,15)
            # Two actual signed ordinary weights and different high ratios on v.
            bet1,bet2=F(2,9),F(-6,5)
            rho1,rho2=variate(v),variate(v)+F(7,13)
            tap1,tap2=F(4,5),F(-2,17)
            C1=v*(tap1*bet1+tap2*bet2)
            C2=Z(v)*(tap1*bet1*rho1+tap2*bet2*rho2)
            Eval=lambda t: Sv if t==v else Sw if t==w else S(t)
            if not direct:
                Aq=C2*L(nodes,v)
                Bq=Cw*W(w)*L(nodes,w)
                E=C1-C2*v/W(v)
                def bracket(t):
                    if repeat==6:
                        return C*(t-w)+Delta
                    return C*(t-v)*(t-w)+Aq*(t-w)+Bq*(t-v)
                if repeat==6:
                    E=(C1*W(v)/v-C2)*v/W(v)
                fitted=sum(t*Eval(t)*bracket(t)/(W(t)*d(subjects,t)) for t in subjects)+E*Sv
                wanted=C1*Sv-C2*Q(v)+Cw*(w*Sw-W(w)*Q(w))
                assert fitted == wanted
                assert E != 0
            else:
                coeff=derive_coeff(vals)
                qr=lambda t:sum(y*t**j for j,y in enumerate(coeff))
                assert coeff[-1] == 0 and qr(v)==Q(v) and qr(w)==Q(w)
                # Direct polynomial interpolation of the original receiver
                # contributions, not an assumed average of the two v copies.
                weighted_points=[]
                for t in subjects:
                    if t==w:
                        value=Delta*Sw*w/W(w)
                    elif t==v and repeat==7:
                        value=0
                    else:
                        value=C*Q(t)*d(subjects,t)/d(nodes,t)
                        cardinal_w=derive_coeff([(s,F(s==t)) for s in nodes])
                        row=lambda x:sum(y*x**j for j,y in enumerate(cardinal_w))
                        value -= Cw*W(w)*Q(t)*row(w)*d(subjects,t)
                        if repeat==7:
                            value -= C2*Q(t)*row(v)*d(subjects,t)
                    weighted_points.append((t,value))
                high=derive_coeff(weighted_points)[-1]
                if repeat==6:
                    high += C1*Sv-C2*Q(v)
                else:
                    raw = (tap1*(bet1*v*Sv-Z(v)*bet1*rho1*Q(v))
                           + tap2*(bet2*v*Sv-Z(v)*bet2*rho2*Q(v)))
                    assert raw == C1*Sv-C2*Q(v)
                    # The independent interpolant already charged -C2 Q(v).
                    high += raw + C2*qr(v)
                assert high == C1*Sv-C2*Q(v)+Cw*(w*Sw-W(w)*Q(w))
            assert W(v) and W(w)
print("Both e=0,1: reduced hull fit and separate nonzero repeated-amplitude correction verified.")

# The two original scalar calculations have the identical degree/guard
# ledger after replacing W(t) and reducing all three counts by one.
for line in (here/"PINNED.tsv").read_text().splitlines()[1:]:
    folder, pin=line.split("\t")
    if not ("nonzero-square-first-repeat-" in folder):
        continue
    p=next(r/folder for r in roots if (r/folder/"SHA256SUMS").is_file() and
           sha256((r/folder/"SHA256SUMS").read_bytes()).hexdigest()==pin)
    run([executable, str(p/"gate.py"), *argv[1:]],check=True,cwd=p)
