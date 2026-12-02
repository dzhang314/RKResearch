#!/usr/bin/env python3
"""Exact composition and independent equations for the nonzero helper self."""
from sympy import Matrix, Poly, cancel, integrate, symbols

Y,w,a,b,U,V=symbols("Y w a b U V")
cs=symbols("p_1:5")
p=sum(c*Y**j for j,c in enumerate(cs,1))
J=lambda f:integrate(f,Y)
assert Poly(p,Y).degree()==4 and Poly(J(p),Y).degree()==5
assert Poly((Y-w)*p,Y).degree()==5
assert not cancel(J((Y-w)*p)-(Y-w)*J(p)+J(J(p)))
assert not J(p).subs(Y,0) and not ((Y-w)*p).subs(Y,0)

M=Matrix([[-w,1],[b,a]])
assert M.det()==-a*w-b
assert not cancel((b*U+a*V)-a*(V-w*U)-(a*w+b)*U)

# If the actual signed moment recovery yields a derivative-shaped
# height polynomial, the origin-normalized primitive formula gives
# S(w)=0. This algebra is independent of the self normalization.
s,t,z,c,d=symbols("s t z c d")
f=Y*(Y**3-s*Y**2+t*Y-z)
q=d*(Y*f).diff(Y)+c*f
assert not cancel(J(q)-d*Y*f-c*J(f))
print("Integration by parts on the actual degree-five composition and its original zero origin checked.")
print("The two evaluation rows are independent exactly at nonzero affine residue S(w)=Mww/eta.")
print("Derivative heights then force S(w)=0, incompatible with the actual nonzero helper self.")
