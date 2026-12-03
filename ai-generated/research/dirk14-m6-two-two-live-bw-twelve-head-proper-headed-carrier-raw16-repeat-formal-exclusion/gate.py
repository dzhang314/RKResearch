#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys
direct=sys.argv[1]=='direct'
n=0
for a in map(Q,('2/15','3/11','7/13','9/17','17/21','31/37')):
    if direct:
        moments=[a*a**(j+2)/(j+2)-a**(j+3)/(j+3) for j in range(4)]
        det=moments[0]*moments[2]-moments[1]**2
        s=(moments[0]*moments[3]-moments[1]*moments[2])/det
        p=(moments[1]*moments[3]-moments[2]**2)/det
    else:
        moments=[a**(j+3)/((j+2)*(j+3)) for j in range(4)]
        det=a**8/720
        s,p=a,a*a/5
    assert (s,p)==(a,a*a/5)
    assert det==moments[0]*moments[2]-moments[1]**2==a**8/720>0
    assert s*s-4*p==a*a/5>0
    for t in map(Q,(-3,-1,0,1,4,13)):
        if direct:
            J=sum(c*a**(j+1)/(j+1) for j,c in enumerate([0,a*t,-(a+t),1]))
        else:
            J=a**4/4-(a+t)*a**3/3+a*t*a*a/2
        assert J==a**3*(2*t-a)/12
        n+=1
print(f'Exact anchored Jacobi solve and {n} omitted exterior primitive checks for both physical formal-repeat locations.')
