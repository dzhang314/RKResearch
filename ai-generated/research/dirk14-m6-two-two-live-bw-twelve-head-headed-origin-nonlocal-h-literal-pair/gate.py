#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys
direct=sys.argv[1]=="direct"
n=0
for a,b,u,v in product((Q(-3,4),Q(9,7)),(Q(-7,2),Q(3,8)),(Q(-1,5),Q(2,9)),(Q(-6,13),Q(4,11))):
    assert u!=v
    r=[a*u**i+b*v**i for i in range(4)]
    if direct:
        c=r[1]*r[3]-r[2]**2
    else:
        c=a*b*u*v*(u-v)**2
    assert c==r[1]*r[3]-r[2]**2!=0
    H=b*u*v
    cash=(a*H,-a*H)
    assert sum(cash)==0
    n+=1
assert n==16
print("16 exact signed nondegenerate cubic-moment controls and opposite raw pair normalization.")
