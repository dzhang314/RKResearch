"""Exact weighted quadratic and uncompensated scalar test."""
from fractions import Fraction as F
from sys import argv
assert argv[1:] in ([],["direct"])
z0=(F(1),F(-2),F(7,4),F(2,11))
s0=(F(0),F(1),F(-3),F(7,4),F(2,11))
count=0
for z in z0:
    C=F(3,10)*z*z
    L=-F(6,5)*z
    for s in s0:
        if not argv[1:]:
            q=[C,L,F(1)]
            p=[F(0),F(0),-s*q[0],q[0]-s*q[1],q[1]-s*q[2],q[2]]
            prim=lambda a:sum(c*z**(i+1)/(i+1) for i,c in enumerate(a))
            assert prim([0,0]+q)==0
            assert prim([0,0,0]+q)==z**6/600
            value=prim(p)
        else:
            J=lambda k:z**(k+1)/(k+1)
            I=lambda k:J(k+2)+L*J(k+1)+C*J(k)
            assert I(2)==0 and I(3)==z**6/600
            value=I(3)-s*I(2)
        assert value==z**6/600 and value
        count+=1
print("Four-support weighted cardinal quadrature identity checked:",count)
