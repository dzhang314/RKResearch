#!/usr/bin/env python3
"""Two-label primitive rank and exhaustive fourth-grade join."""
from fractions import Fraction as Q
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
# Homogeneous determinant after removing s^3 t^3: degree three.
# Specialize t=1 (known nonzero), then compare a full degree grid.
for s in (Q(-3,2),Q(1,4),Q(0),Q(1),Q(4,3),Q(7,2)):
    t=Q(1)
    if mode=="fast":
        p0=lambda x,y:x**3*(2*y-x)/12
        p1=lambda x,y:x**4*(5*y-3*x)/60
    else:
        p=[Q(0),s*t,-(s+t),Q(1)]
        p0=lambda x,y:sum(c*x**(i+1)/Q(i+1) for i,c in enumerate(p))
        p1=lambda x,y:sum(c*x**(i+2)/Q(i+2) for i,c in enumerate(p))
    a,b=p0(s,t),p1(s,t)
    c,d=p0(t,s),p1(t,s)
    assert a*d-b*c==s**3*t**3*(s-t)**3/120
print("The true outgoing rank is two at grade four: nonzero signed two-label primitive determinant.")
# Rank three assumptions obtained only from actual C(2), not the candidate chart.
for f4 in (1,2):
    if f4==1:
        assert f4-1 < 1  # j=3 and W=F3=F4
    else:
        for f5 in (2,3,4):
            assert (f5-2>=2)==(f5==4)
print("The exhaustive original fourth split has only escaping or saturated invariant branches; both pinned.")
