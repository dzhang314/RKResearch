#!/usr/bin/env python3
"""Exact identities used by the monomial chronological and weighted cap."""
from sympy import Matrix,Poly,Rational as Q,expand,symbols
Y,k,h,tau,b,nu,s,t=symbols("Y k h tau b nu s t")
p=k*Y**4
J=lambda x:Poly(x,Y).integrate().as_expr()
assert expand(J(p)-p*Y/5)==0 and expand(J(Y*p)-p*Y*Y/6)==0
a=(tau-Y/5)*(h-p)
c=Y*(tau-Y/6)*(h-p)
assert expand(c-Y*a-Y*Y*(h-p)/30)==0
assert expand(b*0+b*2*nu*Y**4-(b+b)*nu*Y**4)==0
P=Y**2-s*Y+t
M=Matrix([[Q(1,5+i+j)for i in range(3)]for j in range(3)])
v=Matrix([t,-s,1])
assert expand(J(Y**4*P**2).subs(Y,1)-(v.T*M*v)[0])==0
assert [M[:i,:i].det()for i in (1,2,3)]==[Q(1,5),Q(1,1260),Q(1,8890560)]
print("Original separated monomial propagation and equal-share physical pooling need no new height division.")
print("The scalar degree-eight moment has positive definite X^4 Gram pairing; the two original old sites are B2 zeros.")
