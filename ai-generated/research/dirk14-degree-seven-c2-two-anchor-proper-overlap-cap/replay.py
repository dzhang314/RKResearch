#!/usr/bin/env python3
"""Exact first-head equation, old Jacobi constant and scalar slack."""
from sympy import Poly, QQ, Rational as R, cancel, jacobi, symbols

s,u,a,w,t=symbols("s u a w t")
D0=w*(a-s)
D1=w*(a*s-s*s/2)
assert cancel(D1-s*D0-w*s*s/2)==0
p=u*u/(2*(u-s))
q=u-p
assert cancel(p*s+q*u-u*u/2)==0
assert cancel(p*s*s+q*u*u-u**3/3-u*u*(u-3*s)/6)==0
L=Poly(t*(t-1)*jacobi(6,1,1,2*t-1),t,domain=QQ)
assert L.degree()==8 and L.LC()==3003
assert L.eval(0)==L.eval(1)==0
assert all((Poly(t**j,t)*L).integrate().eval(1)==0 for j in range(6))
assert -((Poly(t**6,t)*L).integrate().eval(1))/L.LC()==R(1,154594440)
print("physical shared-head and first-off equations: exact, nonzero head tap")
print("proper overlap forces polynomial gamma6 and non-tilted old Jacobi contact")
print("sixth correction pad fixes degree-fourteen scalar excess 1/154594440")
