#!/usr/bin/env python3
"""Exact QQ checks for two forward marks in the four-dormant weighted Jacobi reduction."""
import sympy as s

X, x, u = s.symbols("X x u")
Q = s.Rational
J5 = 462*X**5-1260*X**4+1260*X**3-560*X**2+105*X-6
J6 = 1716*X**6-5544*X**5+6930*X**4-4200*X**3+1260*X**2-168*X+7
K2 = X**2-Q(6,5)*x*X+Q(3,10)*x**2
K3 = X**3-Q(12,7)*x*X**2+Q(6,7)*x**2*X-Q(4,35)*x**3
A = s.Poly(J5.subs(X,x), x, domain=s.QQ)
B = s.Poly(J6.subs(X,x), x, domain=s.QQ)

def mark(poly, k, z):
    return s.expand(sum(c*z**(d[0]+k+1)/Q(d[0]+k+1) for d,c in s.Poly(poly,X).terms()))

def bezout(f, g):
    U, V, G = s.gcdex(f, g)
    assert G == s.Poly(1, x, domain=s.QQ)
    assert U*f + V*g == G
    return (U.degree(),V.degree())

for p in (J5,J6):
    assert all(mark(p,k,1) == 0 for k in range(1,6))
for p in (K2,K3):
    assert all(mark(p,k,x) == 0 for k in (1,2))
print("Both weighted Jacobi polynomials and both scaled forward forms satisfy the exact moments.")
print("Adjacent Jacobi Bezout degrees:", *bezout(A,B))

rem2 = s.rem(s.Poly(J5,X), s.Poly(K2,X))
const2 = s.Poly(rem2.nth(0),x,domain=s.QQ).clear_denoms()[1].primitive()[1]
assert const2.as_expr() == -29106*x**5+89775*x**4-94500*x**3+35000*x**2-1250
print("Quadratic constant remainder =", const2.as_expr())
print("Quadratic Bezout degrees:", *bezout(A,const2))

cross = J5.subs(X,x)*J6-J6.subs(X,x)*J5
quot, rem = s.div(s.Poly(cross,X),s.Poly(X-x,X))
assert rem.is_zero and quot.degree() == 5
assert s.expand(quot.as_expr()*(X-x)-cross) == 0
cubic = s.Poly(K3+u*K2,X)
remainder = s.rem(quot,cubic)
R = [s.Poly(remainder.nth(k),u,x,domain=s.QQ).clear_denoms()[1].primitive()[1].as_expr()
     for k in range(3)]
assert [(s.degree(r,u),s.degree(r,x)) for r in R] == [(3,10),(3,9),(3,8)]
print("Cubic remainder degrees (u,x):", [(s.degree(r,u),s.degree(r,x)) for r in R])

projected = []
for j, expected_degree, quotient_degree in ((1,48,33),(2,45,30)):
    res = s.Poly(s.resultant(R[0],R[j],u),x,domain=s.QQ).primitive()[1]
    q, err = s.div(res,A**3)
    assert res.degree() == expected_degree and q.degree() == quotient_degree and err.is_zero
    assert res == (A**3)*q
    projected.append(q)
    print("Cubic projection", (0,j), "has degree", res.degree(), "; after exact division:", q.degree())
print("Cubic quotient Bezout degrees:", *bezout(*projected))
mods = [s.Poly(p.clear_denoms()[1].primitive()[1].as_expr(),x,modulus=13) for p in projected]
assert [p.degree() for p in mods] == [33,30]
assert s.gcd(*mods).degree() == 0
print("Independent finite sanity check: degree-preserving modulo 13 quotient gcd is 1.")
