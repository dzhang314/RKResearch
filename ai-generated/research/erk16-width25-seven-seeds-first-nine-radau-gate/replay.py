#!/usr/bin/env python3
from flint import fmpq_poly, fmpq
x=fmpq_poly([0,1])
H=x**4*(1-x)**3
for _ in range(3):H=H.derivative()
P,r=divmod(H,x)
assert r.is_zero()
P/=P[3]
assert P==fmpq_poly([fmpq(-4,35),fmpq(6,7),fmpq(-12,7),1])
assert all((x**(k+1)*P).integral()(1)==0 for k in range(3))
assert (P**2).integral()(1)==fmpq(1,1225)
assert P[0]**2==fmpq(16,1225)
assert (P**2).integral()(1)/P[0]**2==fmpq(1,16)
print('exact normalized three-provider Radau cubic and origin mass 1/16')
