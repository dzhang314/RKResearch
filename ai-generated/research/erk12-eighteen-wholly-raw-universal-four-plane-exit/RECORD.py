#!/usr/bin/env python3
"""Exact identities, S_0 basis and unit-fibre rank-five minor."""
import sympy as s
X=s.symbols('X')
G=X**3*(X-1)**3
U,V=s.diff(G,X,2),s.diff(G,X)
J=lambda p:s.integrate(p,X)
ell=lambda p:s.integrate(p,(X,0,1))
S=[X**k-s.Rational(2,k+1)*X for k in range(2,6)]
S0=[U,V,X*U]
assert all(p.subs(X,0)==p.subs(X,1)==ell(p)==0 for p in S0)
coeff=lambda p,k:s.Poly(p,X).nth(k)
assert s.Matrix([[coeff(p,k) for p in S0] for k in range(1,6)]).rank()==3
assert s.expand(J(X*U)-X*V+G)==0
assert s.expand(-2*V+X*U+4*X*V-X*X*U+6*G)==0
cols=[(X-1)*p for p in S]+[V]
assert all(p.subs(X,0)==p.subs(X,1)==0 for p in cols)
assert s.Matrix([[coeff(p,k) for p in cols] for k in range(1,6)]).det()==s.Rational(1,10)
print('S_0 basis, two exact trace identities, unit-fibre minor 1/10')
