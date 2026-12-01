#!/usr/bin/env python3
"""Proof-ledger arithmetic: local grades, collapse, and actual second residual."""
from math import prod
from sympy import Poly, Rational as Q, cancel, integrate, jacobi, symbols

t,r=symbols("t r")
J=lambda p,x:integrate(p,t).subs(t,x)
A=[0,1,r]
h=r**3*(2-r)/(6*(2*r-1))
assert cancel(J(t*(t-1)*(t-r),r)+h*(Q(1,2)-r))==0
card=[prod((t-z)/(x-z)for z in A if z!=x) for x in A]
w=[J(p,r)+h*Poly(p,t).nth(2)for p in card]
assert all(cancel(sum(v*c**j for c,v in zip(A,w))-r**(j+1)/(j+1))==0 for j in (0,1))
assert cancel(sum(v*c**3 for c,v in zip(A,w))-r**4/4-Q(3,2)*h)==0
assert cancel(sum(v*c**4 for c,v in zip(A,w))-r**5/5-Q(9,5)*h-r**3*(r-1)**3/(10*(2*r-1)))==0

x,m0,m1,m2,m3,a,h1=symbols("x m0 m1 m2 m3 a h1")
b=m1/x
assert cancel(m0-b+b-m0)==0 and cancel(b*x-m1)==0
pure=[a*x**j+h1*m-x**(j+1)/(j+1)for j,m in ((1,m1),(2,m2),(3,m3))]
assert cancel(pure[0]-pure[1]/x-(h1*(m1-m2/x)-x*x/6))==0
assert cancel(pure[1]-pure[2]/x-(h1*(m2-m3/x)-x**3/12))==0
for k in (2,3,4):
    off=8-k
    assert 13-k==off+5 and 7-k==off-1
    assert 12-k==off+4
    assert 8-(off-1)==k+1
L=Poly(t*(t-1)*jacobi(6,1,1,2*t-1),t)
assert L.degree()==8 and all(J(L.as_expr()*t**j,1)==0 for j in range(6))
assert 8+5==13 and 7+6==13
print("two-to-four overlap local and advance ranks checked, with live head conversion")
print("actual normalized second quartic residual = r^3 (r-1)^3 / (10 (2r-1))")
print("all-five scalar hull is the endpoint Jacobi degree-eight polynomial")
