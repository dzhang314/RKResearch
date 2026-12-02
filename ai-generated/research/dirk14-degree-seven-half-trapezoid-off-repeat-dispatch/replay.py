#!/usr/bin/env python3
"""Exact original scalar/read identities in the repeat-pool dispatcher."""
from sympy import Matrix, Rational as Q, cancel, expand, symbols

a,b,ta,tr,x,q,r,s,G=symbols("a b ta tr x q r s G")
pi=Matrix([[1,1,0],[0,0,1]])
w=Matrix([a,b,x])
g=Matrix([ta/(a+b),ta/(a+b),tr/x])
assert (pi*Matrix([u*v for u,v in zip(w,g)])).applyfunc(cancel)==Matrix([ta,tr])
assert pi*(w-Matrix([0,a+b,x]))==Matrix([0,0])
# If the pair total is zero, once weighted scalar values are pooled
# they cannot represent a live pair cofactor. The physical lift still can.
g0=Matrix([0,ta,tr])
assert pi*g0==Matrix([ta,tr])
print("Exact nonzero-pool physical lift and separate zero-pool marker lift.")

first=3*(r-q)*(r-2*q)/q**2
after_two=6*(q-r)*(q-s)/q**2
assert cancel(after_two-first-3*(r-q)*(2*s-r)/q**2)==0
assert expand((s**3*(2*r-s)).subs(s,r/2)-3*r**4/16)==0
print("Exact true two-off return ratio forces the forbidden polar 2s=r.")
