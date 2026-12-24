"""Exact scalar residual-transfer regression, SUNDIALS 7.4.0 source coefficients."""
from fractions import Fraction as F
from math import sqrt

def dot(x,y):return sum(a*b for a,b in zip(x,y))
# SDIRK-5-4, h=1, y'=0, deduced RHS, diagonal 1/4.
B=[100,-98,750,-680,24]
W=[-18,-81,75,0,24]
L=[F(x,24) for x in B]
H=[F(x,24) for x in W]
P=[x-dot(L,H)/dot(H,H)*y for x,y in zip(L,H)]
assert dot(H,P)==0
assert dot(L,P)==dot(P,P)==F(1873351,1454)
assert dot(L,L)==F(14515,8)
assert H[3]==0 and L[3]==-F(85,3)
# SDIRK-2-1-2, h=1, y'=-y, b=(1/2,1/2), bhat=(1,0).
A=[[1,0],[-1,1]]
q=[1,1]
b=[F(1,2)]*2
w=[-F(1,2),F(1,2)]
for ded in (False, True):
    e=[dot(row,q) for row in A] if ded else [-x for x in q]
    r=[x+z for x,z in zip(e,q)] if ded else [x-a for x,a in zip(e,[dot(row,q) for row in A])]
    assert r==([2,1] if ded else [-2,-1])
    if ded:assert [x-a for x,a in zip(e,[dot(row,q) for row in A])]==[0,0]
    else:assert q==[-x for x in e]
    assert dot(b,q)==1 and dot(w,q)==0
print("SDIRK-5-4 invisible gain:",sqrt(dot(P,P)),"unrestricted zero-Jacobian gain:",sqrt(dot(L,L)))
