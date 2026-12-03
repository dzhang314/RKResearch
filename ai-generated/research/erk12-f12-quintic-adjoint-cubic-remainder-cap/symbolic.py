"""Literal degree-six-adjoint raw reductions and Jacobi endpoint/Rolle ingredients."""
from sympy import Poly, Rational as Q, expand, gcd, symbols
X,T,a,u0,u1,u2,u3,q0,q1,q2,q3,q4=symbols("X T a u0 u1 u2 u3 q0 q1 q2 q3 q4")
U=u0+u1*X+u2*X**2+u3*X**3
Q5=X**5+q4*X**4+q3*X**3+q2*X**2+q1*X+q0
R6=(X+a)*Q5+U
assert expand(X*Q5-R6+a*Q5+U)==0
assert expand(X*X*Q5-(X-a)*R6-a*a*Q5+(X-a)*U)==0
assert expand(X**3*Q5-(X**2-a*X+a*a)*R6+a**3*Q5+(X**2-a*X+a*a)*U)==0
E=(1-X)*Q5
assert expand(X*E+a*E+(1-X)*U-(1-X)*R6)==0
assert expand(X*X*E+a*X*E+X*(1-X)*U-X*(1-X)*R6)==0
print("original raw interpolands through fourth mark and C/C² E identities")
J5=X**5-Q(5,2)*X**4+Q(25,11)*X**3-Q(10,11)*X**2+Q(5,33)*X-Q(1,132)
assert J5.subs(X,0)*J5.subs(X,1)!=0
assert Poly(J5,X).count_roots(0,1)==5
assert gcd(J5,J5.diff(X))==1
K=T*J5.subs(X,1-T)
assert Poly(K,T).count_roots(0,1)==6
assert gcd(K.diff(T),K.diff(T,2))==1
print("five distinct interior Jacobi roots and nonzero endpoints; derivative of T·J5(1−T) squarefree")
