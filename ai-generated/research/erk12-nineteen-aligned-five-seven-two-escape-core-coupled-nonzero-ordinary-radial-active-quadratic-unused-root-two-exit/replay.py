#!/usr/bin/env python3
# Symbolic specialization and two finite coefficient-field gcds.
from sympy import Rational, symbols, Poly, cancel, expand
from flint import fmpz_mod_poly_ctx
t,x,a0,b0,k,h2=symbols('t x A B k h2')
D5=132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
A=D5.subs(x,2*t); B=D5.subs(x,t)
h0=-2112*t**5*x**3-12*(4752*t**5-5720*t**4+2400*t**3-480*t**2+40*t-1)*x**2+4*(9504*t**5-13200*t**4+7200*t**3-1920*t**2+200*t-7)*x+8
Q0=528*t**4-528*t**3+180*t*t-24*t+1
assert expand(h0.subs(x,2)+320*t*Q0)==0
N=cancel((-16*x*D5.subs(x,t*x)/A+x**4*(3*x*x-15*x+20))/(x-2))
assert cancel(N.subs(x,2)+32*t*D5.diff(x).subs(x,2*t)/A)==0
assert N.subs(x,0)==0 and cancel(N.diff(x).subs(x,0)+8/A)==0
f=x*x*(2-x); dl=-3*x*x-9*x+4+16*B/A
a1=symbols('a1'); dq=dl+12*a1*(x-1)
assert cancel(A*(N-f*dq)-x*(x-1)*(h0-12*A*a1*x*(2-x)))==0

# Show the true characteristic-zero origin factors before reduction.
ja=1/(2*k); lam=-8*k/a0
b=2*x**4-10*x**3+18*x*x;c=-x**4+6*x**3-14*x*x+8*x-4
en=2*b+ja*(-5*a0*x**3*(x-2)-c)
an=(8*k*(en+2*b)-h2*b)/a0
dn=(-3*x*x-9*x+4+16*b0/a0)*b+(x-1)*an
pn=(5*x*x-4*x)*en+(-6*x+6)*ja*b+(-4*x**3+2*x*x)*b
ash=(-10*en+Rational(9,2)*ja*b+20*b)*x*x+(25*en-Rational(21,2)*ja*b-52*b)*x-ja*b
qn=(x*x+ja)*b-x*en;un=7*en-(3*ja+16)*b
wh1=expand(-4*x*dn-lam*pn)
wh2=expand(pn*pn-2*(x-2)*ash*pn+8*x*(x-2)**2*(x-1)*qn*un)
assert [Poly(z,x).degree() for z in (wh1,wh2)]==[7,14]
assert all(Poly(z,x).nth(0)==0 and Poly(z,x).nth(1)==0 for z in (wh1,wh2))
assert expand(b-2*x*x*((x-Rational(5,2))**2+Rational(11,4)))==0
print('Quadratic unused-root-two: exact harmonic and origin-factor identities.')

F7=fmpz_mod_poly_ctx(7)
bar=F7([1,-24,180,-528,528])
assert bar.degree()==4 and bar.is_irreducible()
p=13;t0=8
C=fmpz_mod_poly_ctx(p);X=C.gen();mod=C([1,-24,180,-528,528])
assert mod.degree()==4 and mod(t0)==0 and mod.derivative()(t0)!=0
iv=lambda z:pow(int(z)%p,-1,p)
n=lambda z:int(z)%p
d5=C([-1,20,-120,300,-330,132]);aa=n(d5(2*t0));bb=n(d5(t0));kk=n(264*t0**5)
hh=n(-12*(4752*t0**5-5720*t0**4+2400*t0**3-480*t0**2+40*t0-1))
assert t0!=0 and aa!=0 and kk!=0
j=iv(2*kk); a=n(-8*kk*iv(aa))

# In this step X stands for e.
al=(8*kk*(X+2)-hh)*iv(aa)
D1=-9+al;D0=4+16*bb*iv(aa)-al
ga=20-8*X+3*j
le=-12-ga*a;ls=4*D1+3*ga*a;lp=4*D0-2*ga*a
xi=(X-2)*iv(j)
Cr=j*(112*xi**2-90*xi+18)+18-44*xi
Lr=j*(15-36*xi)+12
F1=-ls-2*le-xi*lp;F2=Cr*lp+Lr*le
er=n((20+3*j)*iv(8))
assert n(j-10)==2 and n(D1(er)-3*er)==3
assert F1.degree()==2 and F2.degree()==3 and F1.gcd(F2).degree()==0
print('Quadratic unused-root-two: one full-degree quartic field, both exceptional distinct-clock branches and regular 2/3 gcd excluded.')

# X is the common later physical clock here.
b=2*X**4-10*X**3+18*X**2;c=-X**4+6*X**3-14*X**2+8*X-4
en=2*b+j*(-5*aa*X**3*(X-2)-c)
an=(8*kk*(en+2*b)-hh*b)*iv(aa)
dn=(-3*X**2-9*X+4+16*bb*iv(aa))*b+(X-1)*an
pn=(5*X**2-4*X)*en+(-6*X+6)*j*b+(-4*X**3+2*X**2)*b
ash=(-10*en+9*j*b*iv(2)+20*b)*X**2+(25*en-21*j*b*iv(2)-52*b)*X-j*b
qn=(X**2+j)*b-X*en;un=7*en-(3*j+16)*b
ww1,rr1=divmod(-4*X*dn-a*pn,X**2)
ww2,rr2=divmod(pn**2-2*(X-2)*ash*pn+8*X*(X-2)**2*(X-1)*qn*un,X**2)
assert rr1==rr2==0 and ww1.degree()==5 and ww2.degree()==12 and ww1.gcd(ww2).degree()==0
print('Quadratic unused-root-two: equal-clock 5/12 polynomials have constant gcd at the simple place above 13.')
