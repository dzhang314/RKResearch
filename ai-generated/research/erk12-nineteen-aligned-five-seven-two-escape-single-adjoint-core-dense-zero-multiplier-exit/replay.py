#!/usr/bin/env python3
from itertools import combinations
from math import isqrt, prod


def require(v, msg):
    if not v:
        raise SystemExit("FAIL: "+msg)


p=491
require(p>=2 and all(p%d for d in range(2,isqrt(p)+1)),"prime")
D=[-1,20,-120,300,-330,132]
def ev(cs,x):
    y=0
    for t in reversed(cs):
        y=(y*x+t)%p
    return y
roots=[0]+[i for i in range(p) if ev(D,i)==0]
require(roots==[0,45,232,246,260,447],"fixed complete simple split")
coeff=[1]
for x in roots:
    out=[0]*(len(coeff)+1)
    for j,v in enumerate(coeff):
        out[j]=(out[j]-x*v)%p
        out[j+1]=(out[j+1]+v)%p
    coeff=out
require([132*c%p for c in coeff]==[0]+[x%p for x in D],"complete split product")
count=0
for u in roots[1:]:
    for selected in combinations([v for v in roots if v!=u],3):
        R=lambda x:prod((x-r)%p for r in selected)%p
        require((R(u)+4*R(u*pow(2,-1,p)))%p!=0,"forward-half contradiction")
        count+=1
require(count==50,"distinct required triples")
print("491 complete split: five nonzero fixed hosts, fifty forward-half tests all nonzero")
