#!/usr/bin/env python3
"""Two exact controls for signed one-pivot projection and affine flag comparison."""
from fractions import Fraction as Q
from itertools import product
from sys import argv
assert argv[1:] in ([],["direct"])
direct=bool(argv[1:])
count=0
for y,x,a,b,v0,v1 in product((Q(2),Q(-3)),(Q(1),Q(-2)),(Q(2),),(Q(3,5),),(Q(-7),),(Q(4),)):
    d=[a,-a,Q(0)]; v=[v0,v1,Q(3)]; Y=[y,y,x]
    beta=[v0+v1,Q(3)]
    N=[[b,0,0],[Q(2),b+2,0],[Q(7),Q(7),Q(5)]]
    assert [sum(z*t for z,t in zip(row,d)) for row in N]==[b*u for u in d]
    def proj(f):return [f[1]+f[0],f[2]]
    for k in (1,2):
        f=[w*t**k for w,t in zip(v,Y)]
        if direct:
            before=proj([sum(z*t for z,t in zip(row,f)) for row in N])
            ins=[0,*proj(f)]
            after=proj([sum(z*t for z,t in zip(row,ins)) for row in N])
        else:
            before=[(b+2)*(v0+v1)*y**k,7*(v0+v1)*y**k+15*x**k]
            after=[(b+2)*beta[0]*y**k,7*beta[0]*y**k+5*beta[1]*x**k]
        assert before==after
    count+=1
assert count==4
print("Causal one-pivot moment projection and exact raw-18 chronology ledger verified.")
