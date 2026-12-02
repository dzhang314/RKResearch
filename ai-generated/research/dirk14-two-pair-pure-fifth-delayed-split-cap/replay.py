#!/usr/bin/env python3
"""Exact polynomial identities for the pure delayed-split exclusion."""
from sympy import Poly, expand, symbols
Y,x,k,a,b,c,V,W,U,beta=symbols("Y x k a b c V W U beta")
p1,p2,p3=symbols("p1 p2 p3")
p=Y*(k*Y**3+p3*Y*Y+p2*Y+p1)
J=lambda f:Poly(f,Y).integrate().as_expr()
assert expand(J(Y*p)+J(J(p))-Y*J(p))==0
assert expand(((Y-c)*V-(b+1)*W-a*U).subs({W:Y*V,U:Y*Y*V})+V*(a*Y*Y+b*Y+c))==0
assert expand((Y-beta)-Poly(Y*(Y-x)/6,Y).diff().as_expr()-(2*(Y-x)/3+(5*x/6-beta)))==0
assert Poly(Y*Poly(p,Y).diff().as_expr()-4*p,Y).all_coeffs()==[-p3,-2*p2,-3*p1,0]
assert J(k*Y**4).subs(Y,x)==k*x**5/5
print("True repeated marks imply V=W=0 in the live quadratic case; the degree-six primitive identity then cancels to Y*p'=4*p.")
