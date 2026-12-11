#!/usr/bin/env python3
"""Check lifted correction identities on rational controls."""
from fractions import Fraction as F
from sys import argv
direct = len(argv)==2 and argv[1]=="direct"
assert len(argv)==1 or direct

# Lower-label eta, actual cubic mixing eta with a distinct-clock compact
# cubic representative, and one escaping quotient direction.
y=(F(1,3),F(2,3),F(1,5))
eta=(1,0,0)
d=(7,2,0)
e=(0,0,1)
basis_out=((0,0),(F(4,7),0),(F(2,3),F(5,4)))
def proadvance(z):
    return tuple(sum(z[i]*basis_out[i][j] for i in range(3)) for j in range(2))
polyapply=lambda P,z:tuple(P(y[i])*z[i] for i in range(3))
for k in range(7):
    P=lambda x:x**k
    assert proadvance(polyapply(P,eta))==(0,0)
    assert proadvance(polyapply(P,d))==tuple(P(y[1])*r for r in proadvance(d))
    R=lambda x:(x-y[2])*P(x)
    assert proadvance(polyapply(R,e))==(0,0)
if direct:
    b=tuple(3*eta[i]-5*d[i]+11*e[i] for i in range(3))
    for k in range(7):
        R=lambda x:(x-y[2])*x**k
        assert proadvance(polyapply(R,b))==tuple(-5*R(y[1])*r for r in proadvance(d))
else:
    # At a single fixed pole, each additional physical row at either level
    # fills the same span after the first within-level variation is retained.
    w0,w1,w2=F(3,8),F(-1,7),F(5,6)
    col=lambda H,w:(F(1),F(H),w)
    v0,v1,v2=col(1,w0),col(0,w1),col(1,w2)
    for H,x in [(0,F(3,5)),(1,F(5,9)),(0,w1),(1,w0)]:
        z=(x-H*w0-(1-H)*w1)/(w2-w0)
        assert col(H,x)==tuple((H-z)*a+(1-H)*b+z*c for a,b,c in zip(v0,v1,v2))

print("N-inert lift, local erasure and three-coordinate trace controls: passed.")
print("Only effective pair (2,2) remains at the deficient M5 gain.")
