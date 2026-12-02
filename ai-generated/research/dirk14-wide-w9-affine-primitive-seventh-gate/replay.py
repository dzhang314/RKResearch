#!/usr/bin/env python3
"""Exact algebra for affine-adjusted V and both genuinely remaining marks."""
from sympy import Poly, expand, symbols
Y,b,c,e,tau,B0,V,W,K,Jp,Jyp,JM,H,M=symbols("Y b c e tau B0 V W K Jp Jyp JM H M")
E=H*V-Jp
F=H*W-Jyp
assert expand(B0*(JM+H*K)+(Y-c)*E-(b+1)*F-
 ((B0*JM-(Y-c)*Jp+(b+1)*Jyp)+H*(B0*K+(Y-c)*V-(b+1)*W)))==0
assert expand((-(Y-c)*E+(b+1)*F).subs({V:b*Y+c,Jp:H*(b*Y+c)-tau*e*M,
                                     Jyp:H*W-Y*tau*e*M})-tau*e*M*(b*Y+c))==0
assert expand((tau*(B0-e*V)).subs(B0,(V-tau)*e)+tau*tau*e)==0

p1,p2,p3,k,m1,m2,m3,m4,a1,a2,a3,a4=symbols("p1 p2 p3 k m1 m2 m3 m4 a1 a2 a3 a4")
q0,k0,k1,k2,l0,l1,l2,l3=symbols("q0 k0 k1 k2 l0 l1 l2 l3")
p=Y*(p1+p2*Y+p3*Y**2+k*Y**3)
M=Y*(m1+m2*Y+m3*Y**2+m4*Y**3+Y**4)
r=Y*(a1+a2*Y+a3*Y**2+a4*Y**3)
V=b*Y+c
# Do not use floating constants in rational comparisons.
from sympy import Rational
B0=k*(Rational(1,5)-b)
J=lambda f:Poly(f,Y).integrate().as_expr()
assert Poly(J(p)-p*V-B0*M,Y).nth(5)==0
assert expand(B0*J(M)-(Y-c)*J(p)+(b+1)*J(Y*p)+J(J(p)-p*V-B0*M))==0
for f in (Y*p,r):
 B=k0+k1*Y+k2*Y**2
 W=l0+l1*Y+l2*Y**2+l3*Y**3
 R0=J(p)-p*V-B0*M; R1=J(f)-p*W-B*M
 T=Poly(B*V-B0*W,Y)
 assert T.degree()<=3
 assert expand(m1*T.nth(0)-(l0*Poly(R0,Y).nth(1)-c*Poly(R1,Y).nth(1)))==0
assert expand(J(p)-Y*p/5-Y**2*(3*p1/10+2*p2*Y/15+p3*Y**2/20))==0
print("Original first two affine-primitive marks force zero self and the exact scalar hull, with no division by the new height.")
print("Both live original remaining contact polynomials are quadratic after the origin factor; the zero B0 branch remains monomial and separate.")
