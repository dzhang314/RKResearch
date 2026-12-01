#!/usr/bin/env python3
"""Exact two weighted moments and the repeat-to-quiet contact."""
from sympy import Matrix, Poly, QQ, Rational as Q, factor, symbols

t,y,x,s,p=symbols("t y x s p")
K=QQ.frac_field(y,x,s,p)
P=lambda f:Poly(f,t,domain=K)
C=P(t*(t-y)*(t*t-s*t+p))
a=C.integrate().eval(y)
b=(C*P(t)).integrate().eval(y)
assert factor(a)==-y**3*(10*p-5*s*y+3*y*y)/60
assert factor(b)==-y**4*(5*p-3*s*y+2*y*y)/60
C=P(t*(t-y)*(t*t-y*t+y*y/5))
assert C.integrate().eval(y)==(P(t)*C).integrate().eval(y)==0
assert factor((P(t-x)*C).integrate().eval(x))==-x**3*(x-y)**3/30
assert C.integrate()==P(t*t*(t-y)**2*(2*t-y)/10)
M=Matrix([[Q(1,i+j+2)-Q(1,i+j+3) for j in range(2)]for i in range(2)])
assert M.det()==Q(1,720)
print("proper repeat forces the two exact Lobatto hull moments")
print("quiet probe -x^3*(x-y)^3/30 and interior primitive: exact")
