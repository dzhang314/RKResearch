#!/usr/bin/env python3
"""Exact arithmetic for the three polynomial/finite clock tests in PROOF.md."""
from itertools import combinations
import sympy as s

X, r = s.symbols("X r")
F = s.Rational
Z = s.sqrt(21)
gs = [X**3*(X-1)**2, X**4*(X-1)**2, X**3*(X-1)**2*(X-F(4,7))]
betas = [F(1,3), F(2,7), F(3,8)]
hs = [X*(5*X**2-5*X+1), X**2*(7*X**2-8*X+2),
      X*(2*X-1)*(7*X**2-7*X+1)]
ps = []
for G,beta,h,n0 in zip(gs,betas,hs,[1,2,1]):
    P = s.diff(G,X,2)
    Q = (1-beta)*X*P + beta*(s.degree(G,X)-1)*s.diff(G,X)
    H = s.cancel((Q-(1-beta)*P)/(X-1))
    assert s.cancel(H/h).is_Rational
    assert P.subs(X,1) != 0
    assert s.Poly(s.gcd(P,H),X).monic().as_expr() == X**n0
    ps.append(P)
assert s.integrate(X**2*(X-1)*hs[0],(X,0,1)) == -F(1,420)
assert s.integrate((X-1)*hs[1]/X,(X,0,1)) == -F(1,60)
assert s.factor(s.Matrix([[1/F(k+1),1,r**(k+1)/F(k+1)]
                         for k in (1,2,3)]).det()) == r**2*(r-1)**2/24

a,m,b = (7-Z)/14,F(1,2),(7+Z)/14
clocks = [s.S.Zero,a,m,b,s.S.One]
weights = [F(1,20),F(49,180),F(16,45),F(49,180),F(1,20)]
for k in range(7):
    assert s.simplify(sum(w*c**k for w,c in zip(weights,clocks))) == 1/F(k+1)
for c in clocks[1:]:
    assert s.simplify(ps[-1].subs(X,c)) != 0

expected = [7*(Z-7)/72,F(7,9),-7*(Z+7)/72]
for (x,y),witness in zip(combinations([a,m,b],2),expected):
    z = ({a,m,b}-{x,y}).pop()
    J = s.integrate(s.expand(X*(X-x)*(X-y)),X)
    d = s.simplify(sum(J.subs(X,q)/ps[-1].subs(X,q) /
                       s.prod(q-q2 for q2 in [x,y,z] if q2 != q) for q in [x,y,z]))
    assert s.simplify(d-witness) == 0 and s.simplify(d) != 0
    print("second divided difference:", d)
print("checked 3 exact gcds, 2 moments, 1 determinant, 7 Lobatto moments, 3 divided differences")
