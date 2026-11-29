#!/usr/bin/env python3
"""Exact scalar pencil and Jacobi divisibility companion."""
from fractions import Fraction as F
from replay import X,U as L,sp,integral
from adjoint_gate import H5,anchor,I,ev

a=sp.symbols("alpha")
J=lambda n:sp.jacobi(n,1,1,2*X-1)
Q=J(7)+sp.Rational(23,9)*J(5)+a*(J(6)-sp.Rational(7,8)*J(5))
Q0=Q.subs(X,0); Q1=Q.subs(X,1)
assert sp.expand(J(6)-sp.Rational(7,8)*J(5)-sp.Rational(49,4)*L)==0
assert sp.expand(Q-Q0*L-sp.Rational(80,21)*X*J(6))==0
assert sp.expand(integral((1-X)*Q)-Q0/49)==0
assert sp.expand(integral(X*Q)-sp.Rational(10,21))==0
assert sp.expand(Q1-(sp.Rational(70,3)+sp.Rational(7,4)*a))==0
assert all(sp.expand(integral(X*(1-X)*Q*X**k))==0 for k in range(5))
print("Exact weighted Christoffel pencil and alpha-independent J6 remainder.")

t5=[(84,86),(265,267),(499,501),(733,736),(914,917)]
t6=[(63,66),(203,206),(394,397),(603,606),(794,798),(934,938)]
for n,boxes in ((5,t5),(6,t6)):
    assert len(boxes)==n
    f=J(n)
    for a,b in boxes:
        assert 0<a<b<1000
        assert f.subs(X,F(a,1000))*f.subs(X,F(b,1000))<0
assert all(b6<a5<b5<aa6 for (a6,b6),(a5,b5),(aa6,bb6) in zip(t6,t5,t6[1:]))
print("Five and six exact disjoint sign brackets strictly interlace.")

# The repaired fifth branch violates the pencil root distribution
# independently of the explicitly failed scalar sum.
for a,b in [(F(-472,1000),F(-470,1000)),(F(26,1000),F(27,1000))]:
    assert ev(H5,I(a)).sign()*ev(H5,I(b)).sign()==-1
    assert (anchor*I(a,b)).hi<F(84,1000)
print("The repaired quartic has two roots left of the first J5 root; impossible for any pencil member.")
