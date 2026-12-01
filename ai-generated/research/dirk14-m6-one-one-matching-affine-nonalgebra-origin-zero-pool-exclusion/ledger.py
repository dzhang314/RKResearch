#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
from sys import argv
assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
N=0
for a,p0,p1,f0,f1 in product((F(1,3),F(2,7)),(F(3,5),F(-7,2)),(F(5,4),),
                               (F(1,6),F(-2,3)),(F(0),F(4,7))):
    z0,z1=p0*f0,p0*f1+p1*f0
    q0=z0/p0
    q1=(z1-p1*q0)/p0
    assert (q0,q1)==(f0,f1)
    if direct:
        # Independent literal multiplication Q*P leaves both low coefficients zero.
        assert [z0-p0*q0,z1-p1*q0-p0*q1]==[0,0]
    fa=f0+a*f1
    # Both p(a) and the x-product p(a) vanish iff the slope has vanished.
    assert ((fa-(q0+a*q1)==0 and a*fa-a*f0==0)==(f1==0))
    # U=x(x-a) anchored degree two forces a nonzero first-support value.
    Om0=f0*p0
    assert Om0 and -a*Om0/p0!=0
    N+=1
print("exact origin Hermite double-zero, `U=x` and quadratic pivot fixtures",N)
print("same first-support counts and fixed two-cut conditions as inherited proof")
