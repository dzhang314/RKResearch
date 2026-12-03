#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys
direct=sys.argv[1]=="direct"
n=0
for b,r,z in product((Q(-7,9),Q(5,11)),(Q(-1,13),Q(2,3)),(Q(-4,7),Q(9,5),Q(1),Q(2))):
    p1=b*z*z/2-r;p2=b*z**3/3-r
    if direct:
        c=p2-z*p1
    else:
        c=(z-1)*r-b*z**3/6
        assert c==p2-z*p1
    if z==1:assert c==-b/6!=0
    # A preceding zero source is irrelevant to beta y^2 = z beta y.
    assert Q(0)*z*z==Q(0)*z
    n+=1
assert n==16
print("16 exact signed projected first-input controls; inverse unit cannot be the first weighted nonzero detection.")
