#!/usr/bin/env python3
"""Exact scalar replay for the common-root fibre test (requires SymPy)."""
import sympy as sp

x, u, v = sp.symbols("X u v")
def L(t):
    return 42*t**4 - 84*t**3 + 56*t**2 - 14*t + 1
def H(t):
    return t * L(t)

hu, raw_remainder = sp.div(H(x)-H(u), x-u, x)
assert raw_remainder == 0
j = (60 * sp.integrate(hu, (x, 0, v))).expand()
assert sp.Poly(j,u,v).domain == sp.ZZ

# All 5 source roots times all 4 nonorigin target roots; neither distinctness
# nor irreducibility of either polynomial is assumed.
basis = [u**i*v**k for i in range(5) for k in range(4)]
def reduced(z):
    return sp.Poly(sp.rem(sp.rem(z, H(u), u), L(v), v), u, v, domain=sp.QQ)
cols = []
for m in basis:
    r = reduced(m*j)
    cols.append(sp.Matrix([r.coeff_monomial(t) for t in basis]))
matrix = sp.Matrix.hstack(*cols)
det = matrix.det()
col = matrix.inv()[:,0]
D = sp.ilcm(*(a.q for a in col))
B = sp.expand(D*sum(a*m for a,m in zip(col,basis)))
S, rr = sp.div(sp.expand(B*j-D),H(u),u)
T, rr = sp.div(rr,L(v),v)
assert rr == 0 and all(sp.Poly(z,u,v).domain == sp.ZZ for z in (B,S,T))
assert sp.expand(B*j - S*H(u) - T*L(v)) == D == 7897502

# The total nonterminal masked mass U_v is paid in degree four.
# Its scaled value 30(1-v)U_v = (1-v)J60(v,1)/2 - 1 is a unit
# when (1-v)H'(v) is one, even at the root v=0.
n2 = (1-v)*j.subs({u:v,v:1}, simultaneous=True)-2
massLhs = sp.expand((1-v)*sp.diff(H(v),v)*n2-2)
G, rr = sp.div(massLhs,H(v),v)
assert rr == 0 and sp.Poly(G,v).domain == sp.ZZ
print("rational 20-dimensional multiplication determinant:", det)
print("integer unit certificate:", D, "=", sp.factorint(D))
print("mass inverse checked at all five source roots")

# Independent split-prime cross-check by direct integration of the quotient's
# coefficients. The full split and invertible leading terms matter here.
def j_mod(a,b):
    coeff = [a*(42*a**3-84*a*a+56*a-14)+1,
             42*a**3-84*a*a+56*a-14, 42*a*a-84*a+56,42*a-84,42]
    return sum((60//(k+1))*c*b**(k+1) for k,c in enumerate(coeff)) % 59
roots = [a for a in range(59) if L(a)%59 == 0]
assert roots == [14,23,37,46]
array = [[j_mod(a,b) for b in roots] for a in [0]+roots]
assert all(all(row) for row in array)
print("J60 mod 59, sources [0,14,23,37,46], targets", roots, ":", array)
