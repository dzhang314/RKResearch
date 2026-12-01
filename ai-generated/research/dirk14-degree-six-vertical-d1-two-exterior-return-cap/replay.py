"""Exact return after two distinct exterior clocks, with original polar fifth."""
from sympy import Poly, QQ, Rational as Q, S, symbols, cancel, expand, integrate, interpolate, fraction, div, rem, invert, resultant

r,z,t,H=symbols("r z t H")
one=S.One
J=lambda p,v:integrate(p,(t,0,v))
hr=r*r*(r-3)/6
hz=z*z*(3*r-z)*(r-3)/(6*(3*z-r))
h1=Q(2,3)
kap=3/((r-1)*(r-3))
d=r*r/(2*(r-1))
s1=kap*hz
s2=(-z*z/2-s1*(1-z))/(r-z)
s3=z-s1-s2
assert cancel(s1+s2*r*r+s3*z*z-z**3/3-hz)==0
T0=(d+(r-d)*r**3-r**4/4)/hr
T1=(s1+s2*r**3+s3*z**3-z**4/4)/hz
R0=(d*h1+(r-d)*hr)/hr
R1=(s1*h1+s2*hr+s3*hz)/hz
T=cancel(T0+(t-r)*(T1-T0)/(z-r))
R=cancel(R0+(t-r)*(R1-R0)/(z-r))
C3=(t-1)*(t-r)*(t-z)
J0=J(C3,one)
K=cancel(T.subs(t,1)-1-r-z)
P=cancel(interpolate([(one,H),(r,hr),(z,hz)],t))
m=Poly(cancel(J(P,one)+H*Poly(P,t).nth(2)-H*(R.subs(t,1)-kap*h1+kap*H)),H)
A=(2*r+1)*z*z+(2*r*r-6*r)*z+r*r
assert cancel(K*K*m.nth(0)-J0*K*m.nth(1)+J0*J0*m.nth(2)
              +(r-1)*(z-1)*A*A/(16*(3*z-r)*(z-3*r)**2*(r-3)))==0
assert expand(resultant(A,fraction(K)[0],z)-16*r**4*(10*r*r-8*r+1))==0
assert cancel(J0+(6*r*z-2*r-2*z+1)/12)==0
print("Exact original cleared return square and exhaustive scalar-polar resultant.")

U=T-1-r-z

def quotients(nu,src_z=z):
    V=cancel(P.subs({H:nu,z:src_z},simultaneous=True))
    F=cancel(Poly(V,t).nth(2)-R.subs(z,src_z)+kap*h1-kap*nu)
    k=cancel(Poly(V,t).nth(2)*(Q(1,3)+Poly(F,t).nth(1)))
    C=C3.subs(z,src_z)
    Q3=U.subs(z,src_z)
    R3,remainder=div(cancel(J(C,t)+V*Q3),C,t)
    return k,cancel(F*R3-k*Q3),cancel(J(V,t)+V*F-k*C),cancel(remainder)

k,E,Frem,Rrem=quotients(cancel(-J0/K))
KN=32*r**4+26*r**3*z-131*r**3-31*r*r*z+142*r*r-10*r*z-34*r+6*z
EN=(2*r+1)*z-4*r*r+r
for p in (Frem,Rrem,k+(r-3)*KN/(144*r*r*(r-1)**2*(3*r-1)),
          E-EN*t*(t-1)/(16*(r-1)*(3*r-1))):
    n,_=fraction(cancel(p))
    assert rem(n,A,z)==0
assert expand(resultant(A,KN,z)-32*r*r*(r-1)**4*(2*r+1)**2*(3*r-1))==0
assert expand(resultant(A,EN,z)-8*r*r*(r-1)*(2*r+1)*(3*r-1))==0
special=[(Q(1,3),Q(1,15),Q(160,63),Q(1,28)),(-Q(1,2),-Q(1,14),-Q(49,40),-Q(1,40))]
for v,w,k0,e0 in special:
    assert A.subs({r:v,z:w})==0 and K.subs({r:v,z:w})!=0
    assert cancel(k.subs({r:v,z:w})-k0)==0
    assert cancel(E.subs({r:v,z:w})-e0*t*(t-1))==0
    assert cancel(Frem.subs({r:v,z:w}))==0 and cancel(Rrem.subs({r:v,z:w}))==0
assert expand(A.subs(r,Q(1,3))-(z-1)*(15*z-1)/9)==0
assert expand(A.subs(r,-Q(1,2))-(14*z+1)/4)==0
print("Nonpolar fifth is the same used-label collision on both real roots, with independent degree-loss and 1/3 specializations.")

pol=10*r*r-8*r+1
zp=(2*r-1)/(6*r-2)
hp=r-Q(5,24)
def mod(expr):
    a,b=fraction(cancel(expr))
    assert Poly(b,r,domain=QQ).gcd(Poly(pol,r,domain=QQ)).degree()==0
    return rem(a*invert(b,pol,r),pol,r)
polmark=Poly(cancel(m.as_expr().subs(z,zp)),H)
assert mod(1/polmark.nth(2))
assert all(mod(v)==0 for v in Poly(polmark.as_expr()-polmark.nth(2)*(H-hp)**2,H).all_coeffs())
assert mod(A.subs(z,zp))==0 and mod(K.subs(z,zp))==0
kp,Ep,Fp,Rp=quotients(hp,zp)
assert mod(kp-5*hp)==0
for p in (Ep-t*(t-1)/8,Fp,Rp):
    assert all(mod(v)==0 for v in Poly(p,t).all_coeffs())
print("True polar return mark is a height square, and its actual fifth has k=5ν and collision X*(X-1)/8.")
