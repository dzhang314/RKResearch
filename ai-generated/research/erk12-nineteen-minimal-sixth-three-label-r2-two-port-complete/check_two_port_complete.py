#!/usr/bin/env python3
"""Exact genuine five-primitive plus two-pure two-port elimination."""
from sympy import (Matrix, Poly, Rational, S, cancel, expand, factor, fraction,
                   gcd, integrate, numer, prod, resultant, symbols, zeros)

p, q, Z, a, b, X, s, x, y = symbols("p q Z a b X s x y")


def V(t, n=5):
    return Matrix([t**k for k in range(1, n+1)])


def J(t, n=5):
    return Matrix([t**(k+1)/S(k+1) for k in range(1, n+1)])


det0 = Matrix.hstack(V(s, 4), V(x, 4), J(s, 4), J(x, 4)).det()
assert factor(det0) == -s**4*x**4*(x-s)**4/120
def J_s_coeff(t):
    return cancel(Matrix.hstack(V(1, 4), V(p, 4), J(t, 4), J(p, 4)).det()
                  /det0.subs({s: 1, x: p}))
def J_x_coeff(t):
    return cancel(Matrix.hstack(V(1, 4), V(p, 4), J(1, 4), J(t, 4)).det()
                  /det0.subs({s: 1, x: p}))
A = 2*p*q-3*p-4*q+5
B = 5*p**2-4*p*q-3*p+2*q
wy = -q**2*(p-q)*A/(p-1)**2
wx = -p**3*(p-q)*A/((q-1)*B)
assert cancel((p-1)/(p-q)*J_s_coeff(q) - wy) == 0
assert cancel((p-1)/(q-1)*J_x_coeff(q) - wy/wx) == 0

N, W = (S.One, p, q), (S.One, wx, wy)
d = [prod(t-u for u in N if u != t) for t in N]
lac = [prod(Z-u for u in N if u != t)/h for t, h in zip(N, d)]
v = sum((V(t)/(w*h) for t, w, h in zip(N, W, d)), zeros(5, 1)).applyfunc(factor)
phi = sum((J(t)*l/w for t,w,l in zip(N, W, lac)), zeros(5, 1)).applyfunc(factor)
assert all(cancel(phi[k].subs(Z, 0)-p*q*v[k]/(k+2)) == 0 for k in range(5))

matrix = Matrix.hstack(v, phi, J(Z))
def gate(rows, extra):
    res = cancel(matrix[list(rows), :].det(method="domain-ge")/
                 (Z**2*(Z-1)*(Z-p)*(Z-q)))
    p0, denominator = fraction(res)
    # The only possible denominator factors are guarded.
    for g, _ in Poly(denominator, p, q, Z).factor_list()[1]:
        assert any(Poly(h, p,q,Z).rem(g).is_zero for h in (p,q,p-1,p-q,A))
    return factor(p0/Z**extra)

F = gate((0,1,2), 0)
G = gate((1,2,3), 1)
assert Poly(F,Z).degree() == Poly(G,Z).degree() == 1
lam = p**2-4*p+1
guarded = 2*p*(p-1)**2*(p-q)*(q-1)*(p-2*q+1)*(lam*q+p**2+p)
assert factor(resultant(F,G,Z)-guarded) == 0
assert factor(G.subs(q,(p+1)/2)+Z*(p-1)**4/2) == 0
assert cancel(G.subs(q,-p*(p+1)/lam)-3*p*(p-1)**4*(lam*Z+p**2+p)/lam**2) == 0

f = X*(1-X)*(X**2-a*X+b)
for k in (0,1):
    assert integrate((X**k*f).subs({a:1,b:Rational(1,5)}),(X,0,1)) == 0
M = Matrix([[expand(integrate(X**k*f,(X,0,1))).coeff(h)
              for h in (a,b)] for k in (0,1)])
assert M.det() != 0  # monic orthogonal quadratic is unique
for time, substitute, constraint, expected in (
    (1, 1-p, 5*p**2-5*p+1, -4*(p**2+2*p-1)),
    (p, p-1, p**2-5*p+5, -4*(p**2-2*p-1)),
):
    n, den = fraction(factor(cancel((3*v[1]-2*time*v[0]).subs(q,substitute))))
    assert expand(n-expected) == 0
    assert gcd(n,constraint) == gcd(den,constraint) == 1

qf = Poly(p**2-3*p+1, p)
for e, expected in ((wx,-p), (wy,5*(p-1))):
    n, den = fraction(cancel((e-expected).subs(q,p+1)))
    assert Poly(n,p).rem(qf).is_zero and gcd(Poly(den,p),qf).degree() == 0

Sks = [S(2), S(1)]
for i in range(5):
    Sks.append(Sks[-1]-Sks[-2]/5)
Vp = Matrix(Sks[1:6])
Vu = Matrix([1]*5)
Jp = Matrix([Sks[k+1]/(k+1) for k in range(1,6)])
Jm = Matrix([Sks[k]/(5*(k+1)) for k in range(1,6)])
assert J(1) == S(5)/12*Vp + S(1)/12*Vu
m9 = Matrix.hstack(Vp, Vu, Z*Jp-Jm, J(Z))
assert factor(m9[:4,:].det()-Z**2*(Z-1)**2*(5*Z**2-5*Z+1)/3125) == 0
assert Matrix.hstack(Vp,Vu,-Jm)[:3,:].det() == -Rational(1,250)
Dsc = Matrix.diag(10,75,100,625)
assert Dsc*m9[:4,:] == Matrix([
    [10,10,-1+3*Z,5*Z**2], [45,75,-3+10*Z,25*Z**3],
    [40,100,-2+7*Z,25*Z**4], [175,625,-7+25*Z,125*Z**5]
])
assert Matrix.diag(10,75,100)*Matrix.hstack(Vp,Vu,-Jm)[:3,:] == Matrix(
    [[10,10,-1],[45,75,-3],[40,100,-2]])
print("literal 6/7 fresh, 7/8 forced repeat, literal 9 impossible: exact replay PASS")
