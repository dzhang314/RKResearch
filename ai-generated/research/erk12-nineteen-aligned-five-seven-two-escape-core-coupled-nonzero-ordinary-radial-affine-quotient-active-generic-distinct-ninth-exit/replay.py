#!/usr/bin/env python3
# All elimination is exact over QQ; guards and actual-row origin of the equations are in README.
from sympy import Poly, QQ, Rational as Q, cancel, expand, fraction, gcd, rem, resultant, symbols
X,t,r=symbols('X t r')
D5=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
A=D5.subs(X,2*t); B=D5.subs(X,t)
rho=(16*B-5*A)/(3*A)
a0=-528*t**5
H=2+(3-40*t)*X-2*(4752*t**5-5280*t**4+1800*t**3-240*t**2+1)*X**2+a0*X**3
num=-4*D5.subs(X,t*X)-X**2*(A*(3*X**2-11*X+9)-(A+4*B)*(X-2)**2)
assert expand(num-(X-1)*(X-2)*H)==0
assert Poly(H.subs(X,4),t,domain=QQ).gcd(Poly(H.subs(X,Q(5,2)),t,domain=QQ)).degree()==0

xi,j,lam,pi=symbols('xi j l pi')
e=2+xi*j
U=7*e-3*j-16
gamma=20-8*e+3*j
Qold=X**2-e*X+j
Ash=(-10*e+Q(9,2)*j+20)*X**2+(25*e-Q(21,2)*j-52)*X-j
vcomp=lam*(X-2)+gamma/4
P=2*X*vcomp**2+Ash*vcomp+U*(X-1)*Qold
T=X**2-(2+xi*pi)*X+pi
rr=Poly(rem(P,T,X),X)
R0=rr.nth(0)
R1=cancel((rr.nth(1)+xi*R0)/(2*xi-1))
FA=-20*xi*j+9*j+4*lam+2
FB=8*xi*j-3*j+4*lam-4
FZ=-20*xi*j*lam+14*xi*j+9*j*lam-6*j+4*lam**2-4
assert expand(resultant(R0,R1,pi)-j*U*FA*FB*FZ/16)==0
la=(20*xi*j-9*j-2)/4
common=8*xi*j-3*j-6
assert expand(R1.subs(lam,la)-(pi-j)*common/4)==0
assert expand(R0.subs(lam,la)+(pi-j)*(xi*pi*common+j*(20*xi-9))/4)==0
assert expand(R1-(2*j*(lam-U)+pi*FZ)/2)==0
assert expand(FZ.subs(lam,U)-U*common)==0
assert cancel(R0.subs(lam,U).subs(j,6/(8*xi-3))+3*(20*xi-9)*((8*xi-3)*pi-6)/(2*(8*xi-3)**2))==0

C=j*(112*xi**2-90*xi+18)+18-44*xi
L=j*(15-36*xi)+12
assert expand(R1.subs(lam,gamma/4)-j*(C*pi+L)/4)==0

DD,J1=symbols('D J')
f=X**2*(2-X); NN=DD*f+(X-1)*Qold*J1
RR=f+2*X*(X-1)*(X-2-U)/U
q=6*Qold.subs(X,2)*X/U
W0=(-X**3*(3*X**2-15*X+20)+(14-3*X**2-3*X)*NN/DD)/12
E=cancel(U*(NN**2-NN*DD*RR-q*DD**2*W0)/((X-1)*Qold))
assert cancel(E-(2*X**3*DD**2+X*DD*J1*Ash+U*(X-1)*Qold*J1**2))==0
print('Generic distinct radial-affine: exact cubic-square factorization; both exceptional anchor branches excluded.')

jt=1/(264*t**5*r)
kt=20*t-Q(3,2)-1/r-528*t**5*r
d=A/(704*t**5)
gamma=gamma.subs({j:jt,xi:kt})
C=C.subs({j:jt,xi:kt}); L=L.subs({j:jt,xi:kt})
F1=fraction(cancel(4*d*(rho-2)-gamma*(r*(1-kt)-1)))[0]
F2=fraction(cancel(L*(4*d-gamma)-gamma*r*C))[0]
f1=Poly(resultant(H.subs(X,r),F1,r),t,domain=QQ)
f2=Poly(resultant(H.subs(X,r),F2,r),t,domain=QQ)
assert (f1.degree(),f2.degree())==(30,45)
assert f1.gcd(f2).monic()==Poly(t**13,t,domain=QQ)
print('Generic distinct radial-affine: exact scale resultants degrees 30,45 with monic gcd t^13.')
