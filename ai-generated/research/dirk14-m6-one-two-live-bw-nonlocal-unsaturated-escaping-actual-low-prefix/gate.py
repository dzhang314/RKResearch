#!/usr/bin/env python3
"""Exact controls for a causal kernel correction and the rank-one theta matching."""
from fractions import Fraction as Q
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
dot=lambda u,v:sum(a*b for a,b in zip(u,v))
for W,T,U,Z in ((Q(2),Q(3),Q(4),Q(-1)),(Q(-3),Q(4),Q(0),Q(8)),(Q(1),Q(2),Q(-5),Q(17))):
    k=(T+W*U)/T
    assert k
    if direct:
        # Direct 2x2 operational solve for scalar input and singleton factor.
        Qc=-U*Z/(T+W*U)
        p=Z+W*Qc
    else:
        Qc=(1/k-1)*Z/W
        p=Z/k
    assert Z==p-W*Qc and U*p+T*Qc==0
    assert p==Z/k
d=list(map(Q,(2,0,-5,4)))
s=[Q(1),Q(-2),Q(3),Q(7)]
active=[j for j,x in enumerate(d) if x]
last=max(active)
for want in (False,True):
    # Either use the last dual carrier solely to compensate earlier points,
    # or explicitly prescribe the entire original reading on the actual last raw.
    if direct:
        match=[-x for x in s]
        match[last]=-sum(d[j]*match[j] for j in range(4) if j!=last)/d[last]
        new=[x+y for x,y in zip(s,match)]
    else:
        new=[Q(0)]*4
        new[last]=dot(d,s)/d[last]
        match=[x-y for x,y in zip(new,s)]
    assert dot(d,match)==0 and new[:last]==[0]*last
    if want: assert new[last]*d[last]==dot(d,s)
print("True rank-one theta calibration and causal single-carrier kernel compensation verified.")
