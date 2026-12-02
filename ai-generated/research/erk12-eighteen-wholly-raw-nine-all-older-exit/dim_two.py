#!/usr/bin/env python3
"""Exact fixed rank, vanishing moment, and generalized reflected expansion."""
import sympy as s
X,z=s.symbols('X z')
F=s.Rational
P0=[(X**3*(X-1)**2,F(1,3)),(X**4*(X-1)**2,F(2,7)),
    (X**3*(X-1)**2*(X-F(4,7)),F(3,8))]
for G,beta in P0:
    P=s.diff(G,X,2)
    Q=(1-beta)*X*P+beta*(s.degree(G,X)-1)*s.diff(G,X)
    W=[P,Q,X*P,X*Q]
    assert s.Matrix.hstack(*(s.Matrix([s.Poly(A,X).nth(j) for j in range(7)])
                  for A in W)).rank()==4
    assert all(s.integrate(A,(X,0,1))==0 for A in W)
w,d,h=s.symbols('w d h')
e=s.expand(42*(7*((1-z)*w+d)-8*((1-z*z)*w/2+d-h/2)))
assert e==s.expand(42*w*(z-1)*(4*z-3)+168*h-42*d)
print('all three true W coefficient ranks and vanishing moments; generalized expansion')
