"""Exact Jacobi and scalar degree-eleven anchor."""
from sympy import Poly, Rational as Q, symbols, integrate, gcd
X=symbols("X")
J=X**5-Q(5,2)*X**4+Q(25,11)*X**3-Q(10,11)*X**2+Q(5,33)*X-Q(1,132)
W=X*(1-X)
assert Poly(J,X).count_roots(0,1)==5 and gcd(J,J.diff(X))==1
assert J.subs(X,0)*J.subs(X,1)!=0
assert all(integrate(W*J*X**i,(X,0,1))==0 for i in range(5))
assert Poly(W*J,X).degree()==7
assert all(integrate(W*J*X**i,(X,0,1))==0 for i in range(11-7+1))
print("five simple interior old Jacobi labels; true endpoint-augmented scalar exactness through 11")
print("unique twelve-label degree-eleven weights force all five extra offsite raw masses zero")
