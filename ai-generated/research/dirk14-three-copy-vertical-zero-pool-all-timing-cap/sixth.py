#!/usr/bin/env python3
import sympy as S
Y,r,u,z,k=S.symbols("Y r u z k")
Q=S.Rational
C=S.cancel
la=3*(r-1)*(r-2)
hr=r**3/(36*(r-1))
ar=[6*hr,r/2-6*hr/r]
hu=u**3*(2*r-u)/(36*(r-1)*(2*u-r))
def coeff(s,ns,ms):
 L=S.prod(Y-x for x in ns if x!=s)
 return C(sum(S.Poly(L,Y).nth(j)*v for j,v in enumerate(ms))/(s*L.subs(Y,s)))
ys=[Q(1),r,u]
ms=[u*u/2,u**3/3,u**4/4+la*hu]
au=[coeff(x,ys,ms)for x in ys]
assert C(au[0]-6*hu)==0
P0=C((ar[0]+ar[1]*r**4-r**5/5)/hr)
P1=C((sum(a*x**4 for a,x in zip(au,ys))-u**5/5)/hu)
P=C(P0+(P1-P0)*(Y-r)/(u-r))
Q0=ar[1];Q1=C((au[1]*hr+au[2]*hu)/hu)
H=C(Q0+(Q1-Q0)*(Y-r)/(u-r))
ys2=[*ys,z]
ms2=[z*z/2,z**3/3,z**4/4+la*k,z**5/5+P.subs(Y,z)*k]
az=[coeff(x,ys2,ms2)for x in ys2]
E=C(az[0]-6*k)
kh=C(-E.subs(k,0)/(E.subs(k,1)-E.subs(k,0)))

denz=r*r*u+4*r*r*z+r*u*u-13*r*u*z+4*u*u*z
c0=z**3*(10*r*u-5*r*z-5*u*z+3*z*z)/(60*(r-1)*(u-1)*(z-1))
c1=3*denz/(5*(2*r-u)*(u-1)*(z-1))
assert C(E-c0-k*c1)==0
Hraw=C(az[1]*hr+az[2]*hu+az[3]*k-k*H.subs(Y,z))
Xi=r*u*(r+u)+(r*r-4*r*u+u*u)*z
assert C(Hraw.subs(k,kh)-z**3*(z-r)*(z-u)*Xi**2/(12*(r-1)*(r-2*u)*denz**2))==0
s,t=S.symbols("s t")
q=s*s-3*s+1
A=s*(1+s)+(4-13*s+4*s*s)*t
B=10*s-5*(1+s)*t+3*t*t
assert S.factor(S.resultant(A,B,t))==18*s*(2*s-5)*(5*s-2)*q
assert A.subs({s:Q(2,5),t:1})==0 and A.subs({s:Q(5,2),t:s}).subs(s,Q(5,2))==0
assert S.rem(A.subs(t,1+s),q,s)==0
def red(f):
 a,b=S.fraction(C(f))
 return C(S.rem(a,q,s)*S.invert(S.rem(b,q,s),q,s))
def hcancel(rr,uu):
 return -rr**3*uu**3*(rr+uu)**2*(2*rr-uu)*(5*rr**2-14*rr*uu+5*uu**2)/(36*(rr-1)*(rr*rr-4*rr*uu+uu*uu)**4)
kp=red(hcancel(r,r*s))
cp=-3*(r-1)*(s-1)/(r*r*(1+s))
assert red(Hraw.subs({u:r*s,z:r*(s+1)},simultaneous=True)-cp*(k-kp)**2)==0
assert C(kh.subs(z,-r*u*(r+u)/(r*r-4*r*u+u*u))-hcancel(r,u))==0
print("Original sixth scalar polar and nonzero quadratic marked square checked.")
