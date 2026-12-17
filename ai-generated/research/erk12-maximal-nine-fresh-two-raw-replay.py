"""Exact coefficient/degree guard for the maximal-nine living9/10 raw fit."""
from sympy import Poly, Rational, expand, gcd, integrate, symbols, resultant

X, u, p = symbols("X u p")
Q = X**2 - p*u*X + p
F0 = X*(-1 + 20*X - 120*X**2 + 300*X**3 - 330*X**4 + 132*X**5)
f = X**2*Q*(1 + (5*u-40)*X/3)
t = 18-p*(720-280*u+26*u**2)
V = Poly(expand(180*(Q*f.diff(X)+2*p**2*F0-t*integrate(f, X))), X)
assert all(V.nth(i) == 0 for i in range(4))
E4, E5, E6 = [Poly(V.nth(i), p, u).primitive()[1].as_expr()
              for i in (4, 5, 6)]
# Remove only the already guarded p factor, and choose the signs for
# the exact resultant formulas recorded below.
E4 = Poly(E4, p).exquo(Poly(p, p)).as_expr()
assert Poly(E4, p).degree() == 1
assert Poly(E5, p).degree() == Poly(E6, p).degree() == 2
R5 = Poly(resultant(E4,E5,p),u).primitive()[1].monic()
R6 = Poly(resultant(E4,E6,p),u).primitive()[1].monic()
A = Poly(3086*u**6 - 68875*u**5 + 70740*u**4 + 9037700*u**3
         - 87720100*u**2 + 319554000*u - 413010000,u)
B = Poly(561*u**7 - 15163*u**6 + 123740*u**5 + 232980*u**4
         - 9998200*u**3 + 65400680*u**2 - 184184640*u + 196728480,u)
assert (R5,R6) == (A.monic(),B.monic())
a,b = A.set_modulus(19),B.set_modulus(19)
assert (a.degree(),b.degree(),gcd(a,b).degree()) == (6,7,0)
print(19,(a.degree(),b.degree(),gcd(a,b).degree()))
