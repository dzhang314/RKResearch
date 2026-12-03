#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
import sys

direct=sys.argv[1]=='direct'
if direct:
    count=0
    for x in map(Q,range(3,18)):
        q=x*x-4*x+1
        y=-x*(x+1)/q
        u=-x*(x-2)*(x+1)*(2*x-1)/((x-1)**2*q)
        phi=(6*(1-x)**2*u-x*(1+x))/(5*(1-2*x)*(2-x))
        assert 5*(x-2)*(2*x-1)*q*(phi-y)==-3*x*(x+1)*(x*x-3*x+1)
        count+=1
    # Both sides after clearing have degree <=4; all values are exact.
    assert count==15
else:
    def mul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b): r[i+j]+=u*v
        return r
    # φ(u)q*[5(x−2)(2x−1)] − yq*[...] after factoring x(x+1).
    # Numerator = -6(x−2)(2x−1) - q + 5(x−2)(2x−1).
    den=mul([-2,1],[-1,2])
    q=[1,-4,1]
    assert [-u-v for u,v in zip(den,q)]==[-3,9,-3]

n=0
for b,r,p,F,G in product(map(Q,(-7,4)),map(Q,(-5,0,11)),map(Q,(-4,3)),
                          map(Q,(-3,2)),map(Q,(-5,9))):
    c=Q(5,9)
    if direct:
        # Eliminate the two actual row equations by subtracting a multiple
        # of the pure row, whose U=pG and head term is p*c.
        k=(F*b+G*r)/(G*p)
        scalar_c=r*c-k*(p*c)
    else:
        m=-c/G
        assert p*c+m*G*p==0
        scalar_c=r*c+m*(F*b+G*r)
    assert scalar_c==-F*b*c/G
    n+=1
print(f'True fourth guard and {n} signed/zero-amplitude pure/weighted cancellations for each primitive.')
