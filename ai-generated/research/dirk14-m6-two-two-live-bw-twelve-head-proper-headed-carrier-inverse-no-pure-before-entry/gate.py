#!/usr/bin/env python3
from fractions import Fraction as Q
from math import prod
import sys

direct=sys.argv[1]=='direct'
nx,nz=0,0
for x in map(Q,range(3,16)):
    q=x*x-4*x+1
    ds=5*x*x-14*x+5
    y=-x*(x+1)/q
    den=(x-2)*(2*x-1)
    c1=1+x+y
    c2=x+y+x*y
    c3=x*y
    def J3(z):
        return z**4/4-(1+x)*z**3/3+x*z*z/2
    def J4(z):
        return z**5/5-c1*z**4/4+c2*z**3/3-c3*z*z/2
    def J4x(z):
        return z**6/6-c1*z**5/5+c2*z**4/4-c3*z**3/3
    def phi(z):
        return (6*(1-x)**2*z-x*(1+x))/(5*den)
    def psi_exp(z):
        num=(5*z*z*x**4-30*z*z*x**3+50*z*z*x*x-30*z*z*x+5*z*z
             +6*z*x**4-6*z*x**3-6*z*x*x+6*z*x-x**4-2*x**3-x*x)
        return 2*num/(5*q*ds)
    xyz=(Q(1),x,y)
    vals=[J4x(a)/J3(a) for a in xyz]
    assert [psi_exp(a) for a in xyz]==vals
    for z in map(Q,(-7,-3,-2,-1,0,1,2,4,8)):
        if direct:
            psi=sum(val*prod((z-s)/(a-s) for s in xyz if s!=a) for a,val in zip(xyz,vals))
        else: psi=psi_exp(z)
        # Complete cleared identity: x-degree <=9, z-degree <=7 in the
        # explicit polynomial formula. The interpolation is the exact ψ.
        left=5*den*q*q*ds*((phi(z)-y)*J4x(z)-psi*J4(z))
        right=-z*z*(x-z)*(z-1)*(q*z+x*(x+1))**2*((x-1)**2*q*z+x*(x-2)*(x+1)*(2*x-1))
        assert left==right
        nz+=1
    u=-x*(x-2)*(x+1)*(2*x-1)/((x-1)**2*q)
    # Cleared x-degree ≤4. Both keep the exact fourth and golden factors.
    assert 5*den*q*(phi(u)-y)==-3*x*(x+1)*(x*x-3*x+1)
    assert den-(x-1)**2==x*x-3*x+1
    nx+=1
print(f'Undivided fourth-factor proof grid {nz}; exact low factor and both golden guards at {nx} values.')
