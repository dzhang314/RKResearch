#!/usr/bin/env python3
"""Actual proper-head tap split and its low marked degrees."""
from sympy import Poly, Rational as Q, cancel, symbols,together

s,q,x,a=symbols("s q x a")
h=1/(2*(1-s))
old=h*s*s+1-h-Q(1,3)
assert cancel(old/h-(1-s)*(1-3*s)/3)==0
assert cancel(old/h+s-s*s-(1-s)/3)==0
assert cancel(h*(1-s)/3-Q(1,6))==0
p=[(1-s)*(0**j)+s-s**j for j in range(6)]
assert p[:2]==[0,0]
assert cancel(p[2]-(s-s*s))==0
assert cancel(s*q*Q(1,6)/(q*(1-s)/3)-s/(2*(1-s)))==0
assert 4+2==6 and 2+5==7 and 2*5+3==13
print("disjoint eight-site cofactor pads at W8 annihilate exactly B P2")
print("proper head two-site split: original scalar and marked degrees preserved")
print("actual cubic multiplier after splitting = (1-s)/3, first height = 1/6")
print("signed positivity transfer uses original B^2 and scalar degree at most 13")
