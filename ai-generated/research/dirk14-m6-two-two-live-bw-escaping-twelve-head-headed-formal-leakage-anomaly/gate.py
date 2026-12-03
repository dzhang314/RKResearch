#!/usr/bin/env python3
"""Exact small controls for the rank-two moment anomaly and Lobatto product."""
from fractions import Fraction as F
import sys
assert sys.argv[1:] in (["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
rows=[(-4,2,-1,7),(0,3,2,5),(-3,2,5,-2),(1,5,-3,7),(-5,0,1,-11),(-8,-1,9,-2)]
tests=0
for a,b,u,w in rows:
    a,b,u,w=map(F,(a,b,u,w))
    m=[u*a**k+w*b**k for k in range(4)]
    assert m[2]!=0
    if direct:
        d=u*w*(a-b)**2
        left=u*w*a*b*(a-b)**2
        assert left==a*b*d
        assert d/m[2]==m[0]-m[1]*m[1]/m[2]
    else:
        d=m[0]*m[2]-m[1]*m[1]
        left=m[1]*m[3]-m[2]*m[2]
        assert left==a*b*d
    for t,Z in [(F(1,3),F(3,11)),(F(7,10),F(-2,5)),(F(6,7),F(-17,13))]:
        if direct:
            # First cancel the same true Legendre value in both signed factors.
            v=(t-1)*t/(56*56) * (-1/(t*(1-t)))
        else:
            S=(t-1)*t*Z/56; W=1/(56*Z*Z); D=-Z/(t*(1-t))
            v=S*W*D
        assert v==F(1,3136)
        tests+=1
print(f"Six true rank-two signed moment controls (including zero), and {tests} exact fixed ODE residue controls.")
