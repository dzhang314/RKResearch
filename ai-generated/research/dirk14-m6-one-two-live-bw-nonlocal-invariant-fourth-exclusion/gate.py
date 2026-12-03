#!/usr/bin/env python3
"""Independent exact local Schur/Gram computations with zero-pole cases."""
from fractions import Fraction as Q
from itertools import product
from sys import argv
assert argv[1:] in ([], ["direct"])
direct=bool(argv[1:])
count=0
for be,r,mu,g in product((Q(2),Q(3,2)),(Q(-5),Q(0),Q(4)),(Q(-7),Q(2)),(Q(-3,2),Q(0),Q(1,7))):
    a=be+r*g*g*mu; b=r*g*mu; c=r*mu
    if direct:
        # Recover the same actual Gram on unit and head from a diagonal
        # realization with no positive-sign supposition on the second axis.
        diag=(be,c)
        u=(Q(1),g)
        w=(Q(0),Q(1))
        dot=lambda x,y:sum(d*j*k for d,j,k in zip(diag,x,y))
        assert (dot(u,u),dot(u,w),dot(w,w))==(a,b,c)
        z=tuple(x-g*y for x,y in zip(u,w))
        assert dot(z,z)==be and dot(z,w)==0
    else:
        assert a*c-b*b==be*c
        assert a-2*g*b+g*g*c==be and b-g*c==0
    assert ((a*c-b*b)!=0)==(r!=0)
    count+=1
assert count==36
print("Exact formal-head Gram identity verified in 36 zero, nonzero and signed cases.")
