"""Exact raw nodal reductions and the unavoidable quartic reverse correction."""
from sympy import Poly, Rational as Q, expand, symbols
X,Y,a,b,c,u0,u1,u2,u3,q0,q1,q2,q3,c0,c1=symbols("X Y alpha beta c u0 u1 u2 u3 q0 q1 q2 q3 c0 c1")
Q4=X**4+q3*X**3+q2*X**2+q1*X+q0
U=u0+u1*X+u2*X*X+u3*X**3
C2=X*X+c1*X+c0
R6=Q4*C2+U
assert expand(X*X*Q4-R6+(c1*X+c0)*Q4+U)==0
assert expand(X**3*Q4-(X-c1)*R6-((c1*c1-c0)*X+c1*c0)*Q4+(X-c1)*U)==0
E=(1-X)*Q4
assert expand(X*X*E+c1*X*E+c0*E+(1-X)*U-(1-X)*R6)==0
print("first-through-fourth original raw interpolands and true wrapped C^2E identity")
def D(P):return sum(v*Y**(i+1)/(i+2)for (i,),v in Poly(P,Y).terms())
V=u0+u1*Y+u2*Y**2+u3*Y**3
q=(D(V)-(a+b*Y)*V)/c
assert expand(c*D(q)-(Y-a)*D(V)+(1+b)*D(Y*V))==0
print("weighted reverse operator identity at all real affine slopes")
L=X+a-1
p=-L+L**2*C2/c
assert Poly(p,X).degree()==4 and Poly(p,X).LC()==1/c
print("exceptional slope: exact residual quotient is quartic with coefficient 1/c")
J5=X**5-Q(5,2)*X**4+Q(25,11)*X**3-Q(10,11)*X**2+Q(5,33)*X-Q(1,132)
def I(P):return sum(v/(i+1)for (i,),v in Poly(P,X).terms())
H=I(X*(1-X)*J5**2)
assert all(I(X**i*X*(1-X)*J5)==0 for i in range(5))
assert H>0
print("true monic Jacobi norm is nonzero and all degree-four projections vanish")
