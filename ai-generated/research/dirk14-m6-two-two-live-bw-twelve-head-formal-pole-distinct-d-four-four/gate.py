#!/usr/bin/env python3
"""Exact independent controls for the exterior earlier-head representative under a later pivot."""
from fractions import Fraction as F
import sys
assert sys.argv[1:] in (["fast"],["direct"])
direct=sys.argv[1:]==["direct"]
cases=((4,-1,3,2),(0,5,-7,3),(-4,1,2,-5),(1,-7,-2,-4),
       (0,-11,13,7),(-2,-13,3,-2))
if not direct:
    from flint import fmpq_mat
for i,(bi,bp,dp,v) in enumerate(cases):
    b=[F(bi),F(bp)]; d=[F(-dp),F(dp)]; w=[F(v),F(v)]
    assert all((bp,dp,v,sum(b)))
    if direct:
        q=lambda z:z[0]-z[1]*d[0]/d[1]
        u=q(b); rw=q([s*z for s,z in zip(b,w)])
    else:
        b0=fmpq_mat([[int(s)] for s in b]); d0=fmpq_mat([[int(s)] for s in d])
        outer=d0*fmpq_mat([[0,1]])
        dp0=(fmpq_mat([[0,1]])*d0)[0,0]
        full=fmpq_mat([[1,0],[0,1]])-outer/dp0
        pr=fmpq_mat([[full[0,0],full[0,1]]])
        # True inverse pivot compensation is the first row of [I - d e_p^T/d_p].
        u=F(str((pr*b0)[0,0]))
        rw=F(str((pr*(b0*v))[0,0]))
    assert u==sum(b) and rw==u*v and u!=0
    for c in (F(0),F(2,3),F(1)):
        assert u*c**2==sum(z*c*c for z in b)
print("Six exact live signed pairs: earlier copy, corrected ratio and numerical moment pool all agree.")
