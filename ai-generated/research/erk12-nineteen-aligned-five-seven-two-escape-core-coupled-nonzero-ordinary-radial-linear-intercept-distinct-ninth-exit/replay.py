#!/usr/bin/env python3
# Exact characteristic-zero harmonic and original-frame polynomial identities.
from sympy import Poly, QQ, Rational as Q, cancel, expand, fraction, gcd, rem, resultant, symbols
X,t,r=symbols('X t r')
D5=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
A=D5.subs(X,2*t); B=D5.subs(X,t)
P=-4*X*D5.subs(X,t*X)/(3*A)
M=Q(2,3)+(2*A+4*B)*(X-2)/(3*A)
d0=4+16*B/A; D=-3*X**2-9*X+d0
wv=(14-3*X**2-3*X)/12
w0=-X**3*(3*X**2-15*X+20)/12
assert cancel(12*(M+X*wv)-(X-2)*D)==0
N=cancel((12*P-12*X*w0)/(X-2))
assert Poly(N,X).degree()==5
f=X**2*(2-X)
ht=-2112*t**5*X**3-12*(4752*t**5-5720*t**4+2400*t**3-480*t**2+40*t-1)*X**2+4*(9504*t**5-13200*t**4+7200*t**3-1920*t**2+200*t-7)*X+8
assert cancel(A*(N-f*D)-X*(X-1)*ht)==0
assert Poly(ht.subs(X,4),t,domain=QQ).gcd(Poly(ht.subs(X,Q(5,2)),t,domain=QQ)).degree()==0
double=Poly(rem(ht,-3*X**2-9*X+44,X),X).all_coeffs()
assert len(double)==2 and Poly(double[0],t,domain=QQ).gcd(Poly(double[1],t,domain=QQ)).degree()==0
print('Linear-intercept distinct receivers: exact harmonic cubic; exceptional 4,5/2 and two reused harmonic anchors excluded.')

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

g=symbols('g')
Q2=Qold.subs(X,2)
RR=f+2*X*(X-1)*(X-2-U)/U
q=6*Q2*X/U
W=w0+wv*(f+g)
assert cancel(U*((f+g)**2-(f+g)*RR-q*W)-(2*X**3*(X-1)*Qold+X*Ash*g+U*g*g))==0
Kv=(X-2)*wv+(X-1)*(3*X-7)/3+(X-1)*Qold/(3*Q2)
RF=(2*X**2+(2-3*e)*X+3*j)/(2*X*(X-2))
assert cancel(-6*Q2*Kv/(X*(X-2)**2)+gamma/(2*(X-2))+2*RF/3+3*e-3*j/2-Q(14,3))==0
print('Linear-intercept distinct receivers: exact cubic-square factorization and second slope valid at canceled labels.')

at=-2112*t**5/A
jt=1/(264*t**5*r)
et=-Poly(ht,X).nth(2)/Poly(ht,X).nth(3)-r
kt=cancel((et-2)/jt)
G=gamma.subs({j:jt,xi:kt});Ct=C.subs({j:jt,xi:kt});Lt=L.subs({j:jt,xi:kt})
pT=4*D-G*at*(X-1)*(X-r)
p=Poly(pT,X)
lc,sc,pc=p.nth(2),p.nth(1),p.nth(0)
F1=fraction(cancel(-sc-2*lc-kt*pc))[0]
F2=fraction(cancel(Ct*pc+Lt*lc))[0]
assert Poly(F1,r,t).degree_list()==(5,10)
assert Poly(F2,r,t).degree_list()==(7,15)
f1=Poly(resultant(ht.subs(X,r),F1,r),t,domain=QQ)
f2=Poly(resultant(ht.subs(X,r),F2,r),t,domain=QQ)
assert (f1.degree(),f2.degree())==(45,65)
assert f1.gcd(f2).monic()==Poly(t**22,t,domain=QQ)
print('Linear-intercept distinct receivers: characteristic-zero scale resultants degrees 45,65 with monic gcd t^22.')
