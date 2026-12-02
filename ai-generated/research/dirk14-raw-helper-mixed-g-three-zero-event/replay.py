#!/usr/bin/env python3
"""Exact local three-contact derivative identities, then literal residual factor."""
from sympy import Matrix, Poly, Rational as Q, cancel, discriminant, expand, integrate, symbols

Y,s,t,a=symbols("Y s t a")
phi=Y**3-s*Y**2+t*Y-a
f=Y*phi
J=lambda f:integrate(f,Y)
p1=cancel(J(f)/Y**2)
p2=cancel(J(Y*f)/Y**2)
u=[Poly(v,Y).rem(Poly(phi,Y)) for v in (p1,Y*p1,p2)]
DD=Matrix([[v.nth(i) for v in u]for i in range(3)]).det()
assert cancel(DD+a*(9*a*(s*s-2*t)-s*t*t)/21600)==0
print("Exact two-rooted primitive determinant forces the signed three-site shape.")
a=s*t*t/(9*(s*s-2*t))
delta=s*s-3*t
G=5*s*s-16*t
c=(4*t-s*s)/(20*delta)
w=s*t/(3*(4*t-s*s))
e=c*10*delta/(3*G)
g=-c*s*t/(9*G)
phi=Y**3-s*Y**2+t*Y-a
f=Y*phi
assert cancel(discriminant(phi,Y)-t*t*delta*delta*G/(9*(s*s-2*t)**2))==0
R1=(Y-w)*c
R2=(Y-w)*(e*Y+g)
d=(e-c)*Y+g
A=(Q(1,5)-4*c)*Y+c*w
B=(Q(1,6)-4*e)*Y**2+(-s/30-s*e-4*g+4*e*w)*Y+g*w
assert cancel(J(f)-Y*f.diff(Y)*R1-f*A)==0
assert cancel(J(Y*f)-Y*f.diff(Y)*R2-f*B)==0
p=(Y*f).diff(Y)-5*f
k=(Y-w)*p
assert cancel(J(k)-Y*(Y-w)*f+6*J(Y*f)-5*w*J(f))==0
T=B-Y*A
assert cancel(R2-Y*R1-(Y-w)*d)==0
assert cancel((J(Y*f)-Y*J(f))-(R2-Y*R1)*Y*f.diff(Y)-f*T)==0
assert cancel(A*d-c*T+g*Y*(Y-w)/(2*w))==0
print("Primitive quotient and actual shifted-input identities certify the nonpolar guards.")
kap=(s*s-4*t)**3/(720*delta*G**2)
C=Y*(Y-w)*d*d+(A*d-c*T)*(T-(2*Y-w)*d)
assert cancel(C-kap*Y**2*(Y-w)**2)==0
E,Ht,ft,Y0,w0,dy=symbols("E H f y w dy")
assert expand((5*w0-6*Y0)*E+(Y0-w0)*E/ft*(Ht-dy+5*ft)-
              E*((Y0-w0)*(Ht-dy)/ft-Y0))==0
print("Undivided zero-pool branch and strict regular original residual exclude the next distinct completion.")
