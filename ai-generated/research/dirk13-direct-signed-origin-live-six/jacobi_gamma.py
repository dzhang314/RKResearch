#!/usr/bin/env python3
"""Exact signed-origin scalar family through degree twelve, without surplus."""
from itertools import product
from fractions import Fraction as F
from replay import X,sp,U as L,integral,intervals

alpha,gamma=sp.symbols("alpha gamma")
J=lambda n:sp.jacobi(n,1,1,2*X-1)
Q=J(7)+alpha*J(6)+(sp.Rational(23,9)-sp.Rational(7,8)*alpha+sp.Rational(19,6)*gamma)*J(5)+gamma*J(4)
q0=Q.subs(X,0);q1=Q.subs(X,1)
T=sp.Rational(80,21)*J(6)+sp.Rational(13,3)*gamma*J(5)
def chk(t):assert sp.expand(t)==0
chk(q0-(-sp.Rational(70,3)+sp.Rational(49,4)*alpha-14*gamma))
chk(q1-(sp.Rational(70,3)+sp.Rational(7,4)*alpha+24*gamma))
chk(integral((1-X)*Q)-q0/49)
chk(integral(X*Q)-(10+13*gamma)/21)
chk(Q-q0*L-X*T)
chk(L-(sp.Rational(4,49)*J(6)-sp.Rational(1,14)*J(5)))
det=sp.det(sp.Matrix([[sp.Rational(4,49),-sp.Rational(1,14)],
                      [sp.Rational(80,21),sp.Rational(13,3)*gamma]]))
chk(det-4*(10+13*gamma)/147)
mom=[integral(X*(1-X)*Q*X**k) for k in range(5)]
assert [sp.expand(t) for t in mom]==[0,0,0,0,gamma/2772]
assert sp.Poly(Q,X).LC()==11440
assert 2772*11440==31711680
chk((Q-(q0+sp.Rational(140,3)*X)*L).subs(gamma,sp.Rational(-10,13)))
print("Exact degree-12 moments; degree-13 bush defect gamma/31711680.")
print("Terminal numerator and Jacobi independence determinant vanish together only at gamma=-10/13.")

# A full genuine real rectangle near the preceding member alpha=4.
corners=list(product((F(3999,1000),F(4001,1000)),(F(-1,1000),F(1,1000))))
def sign_rectangle(p):
    vv=[p.subs({alpha:a,gamma:g}) for a,g in corners]
    return 1 if min(vv)>0 else (-1 if max(vv)<0 else 0)
assert sign_rectangle(q0)*sign_rectangle(q1)==1
assert sign_rectangle(10+13*gamma)==1
for a,b in intervals:
    assert sign_rectangle(Q.subs(X,a))*sign_rectangle(Q.subs(X,b))==-1
print("Explicit real two-parameter rectangle: all seven proper roots simple and distinct, all nine weights live.")
