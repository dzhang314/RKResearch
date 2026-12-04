#!/usr/bin/env python3
"""Checks for the headless carrier's lost moments and paired return."""
from fractions import Fraction as F
from sys import argv

mode = argv[1]
assert mode in ("fast", "direct")
# The genuine headless-third two-node hull at r = 1.
Q=[F(3,10),F(-6,5),F(1)]
def integ(p,n=0):
    return sum(c/F(i+n+1) for i,c in enumerate(p))
if mode=="fast":
    L=lambda n: integ(Q,n+1)
    assert L(0)==L(1)==0
    Q2=[sum(Q[i]*Q[j] for i in range(3) for j in range(3) if i+j==k)
        for k in range(5)]
    assert L(2)==integ(Q2,1)==F(1,600)
    for d in (F(-4,7),F(2,5),F(4)):
        assert L(2)-(1+d)*L(1)+d*L(0)==F(1,600)
else:
    P=[F(0)]+Q
    Xp4=[0,0]+[P[i-1]-P[i] for i in range(1,len(P))]+[P[-1]]
    assert integ(P)==integ(P,1)==0
    assert integ(Xp4)==F(1,600)
    for d in (F(-4,7),F(2,5),F(4)):
        g=[0]*6
        for i,c in enumerate(P):
            for j,e in enumerate((d,-(1+d),1)): g[i+j]+=c*e
        assert integ(g)==F(1,600)
print("Both headless-third pure-return primitive tests have the nonzero Jacobi moment 1/600.")

# The normalized two-row functional; all other values are ported earlier.
for bi,ui,uj,g,nu in [
    tuple(map(F,(2,3,-7,11,0))),
    (F(-4,7),F(5,3),F(9,2),F(7,8),F(-8,5)),
]:
    li=1/bi
    lj=-ui/(bi*uj)
    xi=bi*g/ui
    if mode=="fast":
        assert li*bi==1 and li*ui+lj*uj==0
        assert lj*nu*(-xi*uj)==nu*g
    else:
        # Cramer's expressions for the U-killing weighted functional.
        det=bi*uj
        norm,cor=uj/det,-ui/det
        assert (norm,cor)==(li,lj)
        data=(0,-xi*uj)
        assert norm*data[0]+cor*data[1]==g
print("A same-clock pure-U return transfers exactly the clean-sixth scalar recurrence.")
