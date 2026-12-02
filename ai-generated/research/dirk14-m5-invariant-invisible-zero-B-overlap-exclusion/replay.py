#!/usr/bin/env python3
"""Small exact guards added by the handling of the second silent row."""
from fractions import Fraction as F

# Degree two identity; three exact samples. 15 X-14 cannot be
# zero simultaneously with 180 X^2-195 X+26 in characteristic zero.
for x in range(3):
    assert 5*(180*x*x-195*x+26)==(15*x-14)*(60*x-9)+4
x=F(14,15)
assert 180*x*x-195*x+26==F(4,5)

# Polynomial of degree at most five; six exact distinct samples.
# a0+a1 X, b0+b1 X+b2 X^2 are the two repeated-fifth numerators.
for l in range(-3,3):
    a0,a1=588*l*l-280*l+25,560*l
    b0,b1,b2=-1372*l*l+560*l-25,6860*l*l-4760*l+225,6720*l
    assert b2*a0*a0-b1*a1*a0+b0*a1*a1==1680*l*(14*l-5)**2*(14*l+5)**2
assert 588*0**2-280*0+25==25

# Degree-three all-active sixth identities: common residual factor
# forces L=5/3, then X=1. Verify the reduction cleared rationally
# as a bounded polynomial equality after solving the nonzero A1 slope.
def rat(l):
    l=F(l)
    x=2*(l+15)/(5*(l+5))
    q=(l+5)*x/6-l/15
    r2=-5*(l+5)*x*x/(7*(l-5))+l*(l+5)*x/(7*(l-5))-2*l*l/(35*(l-5))
    return q,x, r2-q
for l in (-4,-3,-2,0,1,2):
    a,x,b=rat(l)
    assert a==1
    assert 35*(l-5)*(l+5)*b==-(3*l-5)**2
assert rat(F(5,3))==(1,1,0)
print("exact two-silent transfer guards: Gaussian, active sixth, repeated-fifth sixth PASS")
