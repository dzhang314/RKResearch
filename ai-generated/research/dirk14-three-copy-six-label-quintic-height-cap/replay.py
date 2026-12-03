#!/usr/bin/env python3
"""Exact degree-five same-site six-label shape and chronological debts."""
import sympy as S
Y,l,m,rho,u=S.symbols("Y l m rho u")
q=S.Rational
P=Y**3*(Y-1)**2*(1-7*Y/4)
e=S.diff(P,Y,2);p=S.diff(P,Y)
ell=l+m*Y;c=(rho-1)*(l+m)
r=S.expand(p-ell*e);r5=S.Poly(r,Y).nth(5);r4=S.Poly(r,Y).nth(4)
Ue=(Y-rho)*ell+c
A=Y*(Y-1)/12;B=(2-3*Y)/12
V=S.expand(A*(Y-rho)+B*Ue)
U0=S.cancel(((1+m)*V-ell*Ue)/c)
F6=S.cancel(((Y-rho)*r-c*e)/r5)
R4=S.cancel(F6/(Y*(Y-1)))
J=lambda x:S.integrate(S.expand(x),Y)
def coef(f,k):
 return S.Poly(f,Y).nth(k)
def rem(H,vars):
 K=S.QQ.frac_field(*vars)
 H=S.Poly(H,Y,domain=K)
 E=S.cancel(e/Y)
 scaled=(S.Poly(S.cancel(-J(Y*H.as_expr())/Y)*(Y-rho),Y,domain=K)*S.Poly(E,Y,domain=K).invert(H)).rem(H).as_expr()
 return S.cancel(scaled/(c if l in vars else c.subs(l,ll)))
c5=rem(R4,(l,m,rho))
e5=S.factor(coef(U0,3)+r5*coef(c5,3))
quad0=S.factor(coef(U0,2)+r5*coef(c5,2))
assert e5==0
assert S.cancel(quad0+(3*m+1)*(5*m-1)/(15*(l+m)))==0
print("Complete exterior prefix: true cubic contact and exact original quadratic subtotal.",flush=True)
L=S.solve(R4.subs(Y,u),l)[0]
ll=S.factor(L)
Q3,_=S.div(R4,Y-u,Y)
Q3=S.cancel(Q3.subs(l,ll))
c5b=rem((Y-1)*Q3,(m,rho,u))
e5b=S.factor((coef(U0,3)+r5*coef(c5b,3)).subs(l,ll))
ru=S.cancel(r.subs(Y,u).subs(l,ll))
assert S.cancel(e5b+21*u*(5*m-1)*(u-1)**2/(4*ru))==0
c4=rem(Q3,(m,rho,u))
s4=-coef(R4,3)
e4=S.factor((quad0+(r4+r5*s4)*coef(c4,2)).subs(l,ll))
assert S.cancel(e4+7*u*(rho-1)*(5*m-1)*(u-1)**2/(4*ru))==0
h=35*u**3-60*u**2+30*u-4
q2=7*u**2-8*u+2
assert S.gcd(h,u*q2)==1
# This primitive linear equation is the actual exterior-root relation.
Fh=(l+m*(1-rho+u))*h-(u-rho)*u*q2
assert S.cancel(R4.subs(Y,u)-3*Fh/(2*r5))==0
assert S.gcd(S.Poly(Fh,l).nth(0),S.Poly(Fh,l).nth(1))==1
# The final denominator is the original actual height, even at the polar.
D=m*h-u*q2
assert S.cancel(r.subs(Y,u)-3*u*(rho-1)*D/2-3*u*Fh/2)==0
print("Both chronological debts are exact in the original live height denominator.")
print("Primitive linear exterior-root relation; no canceled cubic guard in the polar.")
