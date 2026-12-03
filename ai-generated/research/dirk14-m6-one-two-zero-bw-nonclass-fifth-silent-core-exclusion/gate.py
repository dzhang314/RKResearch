#!/usr/bin/env python3
"""Independently evaluate the two true prefix-bracket pivots."""
from fractions import Fraction as F
from sys import argv
assert argv[1:] in ([],['direct'])
if argv[1:]==['direct']:
    # At the first bracket's only root, compare the divided power.
    a=F(1,2)
    q=(a**3-1)/(a-1)-F(9,5)
else:
    a=F(1,2)
    assert a-F(1,2)==0
    q=a*a+a+1-F(9,5)
assert q==F(-1,20)
print('The quadratic prefix bracket has value -theta^2/20 at the sole linear root a=theta/2.')
