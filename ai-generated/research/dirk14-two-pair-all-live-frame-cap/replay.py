#!/usr/bin/env python3
"""Exact normalization and early-ratio identities in the weighted dispatcher."""
from sympy import Poly,QQ,Rational as Q,cancel,expand,symbols
Y,r,u,a,b=symbols("Y r u a b")
J=lambda f:Poly(f,Y).integrate().as_expr()
e=lambda f:6*((f.subs(Y,0)+f.subs(Y,1))/2-J(f).subs(Y,1))
assert [e(Y**j)for j in (2,4,5)]==[1,Q(9,5),2]
hr=r**3/(36*(r-1))
hu=-u**3*(2*r-u)/(36*(r-1)*(r-2*u))
k=u/r
assert cancel(hu/hr-k**3*(2-k)/(2*k-1))==0
F=QQ.frac_field(a,b)
x=Poly(Y,Y,domain=F)
Psi=x**10-a*x**9+b
assert [((x**(j+1)).rem(Psi)).nth(9)for j in range(9)]==[0]*8+[1]
print("Exact D4 trapezoidal coefficient 9/5, first-two ratio, and live degree-eight pooled coefficient.")
