#!/usr/bin/env python3
from fractions import Fraction as Q
import sys

direct=sys.argv[1]=='direct'
m=0
for x in map(Q,range(3,15)):
    q=x*x-4*x+1
    y=-x*(x+1)/q
    den=5*(x-2)*(2*x-1)*q
    expected=(
        3*x*(2*x-1)*(x**3-4*x*x+6*x-5),
        3*x*(x+1)*(3*x*x-7*x+3),
        3*(x-2)*(5*x**3-6*x*x+4*x-1),
        3*x*(x+1)*(x*x-3*x+1))
    if direct:
        def phi(z):
            p=z**4/4-(1+x)*z**3/3+x*z*z/2
            j=z**5/5-(1+x)*z**4/4+x*z**3/3
            return j/p
        a=phi(Q(1))
        c=(phi(x)-a)/(x-1)
        factors=tuple(den*(a+c*(z-1)-y) for z in (x,0,1,y))
    else:
        factors=tuple(q*(6*(1-x)**2*z-x*(1+x))-den*y for z in (x,0,1,y))
    # Clearing common denominator, each identity has degree <=5 in x.
    assert factors==expected
    m+=4
print(f'{m} exact cleared affine factors: pure, actual zero, first a and third a.')
