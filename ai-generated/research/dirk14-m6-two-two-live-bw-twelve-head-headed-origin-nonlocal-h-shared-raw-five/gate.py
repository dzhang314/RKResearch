#!/usr/bin/env python3
from fractions import Fraction as Q
import sys
direct=sys.argv[1]=="direct"
for a,b,c in [(Q(1,5),Q(-2,3),Q(4,7)),(Q(1),Q(2),Q(3)),(Q(-2),Q(1),Q(3))]:
    assert len({a,b,c})==3
    if direct:
        # Three distinct nonzero supported pools killed by 0,1,2 require zero.
        det=(b*c*c-c*b*b)-a*(c*c-b*b)+a*a*(c-b)
    else:
        det=(b-a)*(c-a)*(c-b)
    assert det!=0
    # Two repeated classes: both actual d pools and affine multiples are zero.
    values=[a,a,b,b]; d=[Q(3),Q(-3),Q(-5),Q(5)]
    assert all(sum(r*x**j for r,x in zip(d,values))==0 for j in range(4))
    assert all(sum(r*(c+x)*x**j for r,x in zip(d,values))==0 for j in range(3))
print("Three exact signed local shape controls; repeated affine classes preserve literal opposite weight cancellation.")
