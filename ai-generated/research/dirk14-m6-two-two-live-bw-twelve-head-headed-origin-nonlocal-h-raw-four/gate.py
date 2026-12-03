#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys
direct=sys.argv[1]=="direct"
n=0
for t,u,L in product((Q(-2,5),Q(3,4)),(Q(-5,6),Q(7,8)),(Q(-11,7),Q(13,9))):
    assert t!=u
    if direct:
        values=(L*(t-t),L*(u-t))
    else:
        C=-L*t
        values=(L*t+C,L*u+C)
    assert values[0]==0 and values[1]!=0
    assert len({0,t,u})==3
    n+=1
assert n==8
print("Eight exact affine origin-debut controls; a second distinct weighted read cannot precede Z support.")
