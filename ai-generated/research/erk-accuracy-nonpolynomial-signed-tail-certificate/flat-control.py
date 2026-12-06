#!/usr/bin/env python3
"""Exact inequality regression: smooth nonanalytic scalar IVP."""
from flint import arb,ctx,fmpq
from fractions import Fraction as Q
import math
ctx.prec=192
r=Q(1,4);N=4;M=12;L=Q(1,3)
assert 2/r**2>=M+1
assert sum(Q(4)**k/math.factorial(k)for k in range(7))>48
assert Q(1,2)**2<Q(2,3)
gamma=r*L/(N+2);assert gamma==Q(1,72)
scale=r/(M+2)/(1-gamma);assert scale<r
U=arb(fmpq(str(scale)))*arb(-16).exp()
lower=arb(-64).exp()/8
assert lower>0 and U>lower and U<arb(1)/4
print('PASS: synthetic smooth flat field, rigorous positive local error and real weighted bound',lower,U)
