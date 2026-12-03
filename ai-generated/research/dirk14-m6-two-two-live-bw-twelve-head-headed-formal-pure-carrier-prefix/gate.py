#!/usr/bin/env python3
"""Exact controls of the single native carrier subtraction, not a tableau search."""
from fractions import Fraction as Q
from itertools import product
import sys
direct=sys.argv[1]=="direct"

def mul(p,q):
    assert p and q
    out=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):out[i+j]+=a*b
    return out

def closed_p(a,x):
    return x*(x-a)*(x*x-a*x+a*a/5)

def affine_values(a, B, k, value):
    # Independent affine fit from two readings / two-coefficient linear system.
    v=2*a*B+k*value
    if direct:
        intercept=v
        slope=(v-intercept)/a
    else:
        det=Q(1)*a-Q(0)
        intercept=(v*a-v*0)/det
        slope=(v-v)/det
    return [intercept-2*a*B-k*value,slope]

n=0
for a,ss,B,k in product((Q(3,11),Q(1),Q(8,5)),
                        (Q(-27,10),Q(-2,19),Q(1,13),Q(3,2)),
                        (Q(-16,5),Q(0),Q(3,8)),
                        (Q(-12,11),Q(11,17))):
    assert ss not in [0,a]
    if direct:
        value=closed_p(a,ss)
        deriv=ss**4-2*a*ss**3+Q(6,5)*a*a*ss*ss-a**3*ss/5
        assert value==deriv
    else:
        p=mul([Q(0),-a,Q(1)],[a*a/5,-a,Q(1)])
        assert p[0]==0 and p[1]==-a**3/5 and p[2]==Q(6,5)*a*a and p[3]==-2*a and p[4]==1
        value=sum(z*ss**i for i,z in enumerate(p))
        assert value==closed_p(a,ss)
    assert affine_values(a,B,k,value)==[0,0]
    for j in (0,1):
        if direct:
            assert ss**j*value == ss**(j+1)*(ss-a)*(ss*ss-a*ss+a*a/5)
        else:
            assert sum(z*ss**(i+j) for i,z in enumerate(p))==ss**j*value
    n+=1
assert n==72
print("72 exact signed single-carrier subtraction controls; degree-five input and affine loss both preserved.")
