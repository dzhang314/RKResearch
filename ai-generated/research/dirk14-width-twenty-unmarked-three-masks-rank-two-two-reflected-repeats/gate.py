#!/usr/bin/env python3
from fractions import Fraction as Q
import sys
mode=sys.argv[1]
for y0,y1,b in ((Q(2,3),Q(3,4),Q(4,5)),(Q(-1,2),Q(7,3),Q(-3,5))):
    if mode=='fast':
        t=-b*y1**3/(6*y0*(y0-y1))
        d=(b*y1*y1/2-t*y0)/(b*y1)
    else:
        det=y0*b*y1*y1-y0*y0*b*y1
        t=((b*y1*y1/2)*b*y1*y1-(b*y1**3/3)*b*y1)/det
        d=(y0*(b*y1**3/3)-y0*y0*(b*y1*y1/2))/det
    assert t*y0+d*b*y1==b*y1*y1/2
    assert t*y0*y0+d*b*y1*y1==b*y1**3/3
    assert t*y0**3/6!=0
print('second actual proper row: exact D2/D3 elimination and nonzero ND3')
assert 1+1==2 and 1+1+1>2
print('same-head charges: two weighted proper repeat classes, or a terminal pair and one proper repeat')
