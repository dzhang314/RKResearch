"""Exact first and second pure contact arithmetic in both real Q(sqrt(6)) embeddings."""
from pathlib import Path
from runpy import run_path
from sympy import (Poly, Rational as Q, cancel, expand, fraction, gcd, integrate, invert,
                   rem, resultant, sqrt, symbols)

r,t,x,u,w=symbols("r t x u w")
P=5*r*r-14*r+5
J=lambda p,y: integrate(p,(t,0,y))


def ck(a,b=0):
    assert not cancel(a-b)


def red(U):
    n,d=fraction(cancel(U))
    assert Poly(gcd(d,P),r).degree()==0
    return rem(rem(n,P,r)*invert(d,P,r),P,r)


ck(3*(u-2)*(u-1)-6*(1-u)*(1-2*u),-9*u*(u-1))
pre=Path(__file__).resolve().parent.parent/"dirk14-eight-old-one-local-axis-simpson-cap"/"replay.py"
run_path(str(pre),run_name="__main__")

sr=r**3*(2-r)/(2*r-1)
C=t*(t-1)*(t-r)*(t-w)
H=t*(t-r)*(t-w)/((1-r)*(1-w))+sr*t*(t-1)*(t-w)/(r*(r-1)*(r-w))
for pp, ss in zip([0,1,r,w],[0,1,sr,0]): ck(H.subs(t,pp),ss)
F=3*x*x-5*(r+1)*x+10*r
G=(r*r-r+1)*x*x-3*r*(r+1)*x+6*r*r
ck(J(C,w).subs(w,x),-x**3*F/60)
ck(J(H,w).subs(w,x),-x**3*G/(12*(x-r)*(2*r-1)*(x-1)))
ck(resultant(F,G,x),4*r*r*P*P)
ck(25*(r+1)**2-120*r,5*P)
w0=5*(r+1)/6
C=C.subs(w,w0)
H=H.subs(w,w0)
j1,jr=red(J(C,1)),red(J(C,r))
ck(j1,-(45*r-19)/120)
ck(jr,(2579*r-1805)/75000)
d5,mark=red(-J(t*C,w0)),red(J(t*H,w0))
ck(d5,-(171*r-70)/405)
ck(mark,-(31*r-20)/27)
assert all(Poly(gcd(p,P),r).degree()==0 for p in [r,r-1,2*r-1,w0,w0-1,w0-r,j1,jr,mark,d5])
lam=red(d5/mark)
ck(lam,(2*r-1)/9)
print("First pure P4/action of s forces exactly the two real double contacts, with live D5 calibration and flat waiting hulls.")

cx=C.subs(t,x)
hx=H.subs(t,x)
eq1=red(J(H,x)*cx-hx*J(C,x))
eq2=red(J((t-x)*C,x)*cx+lam*(J(t*H,x)*cx-x*hx*J(C,x)))
for sign in [-1,1]:
    rr=(7+sign*2*sqrt(6))/5
    den=w0.subs(r,rr)
    a=Poly(eq1.subs(r,rr),x,extension=sqrt(6))
    b=Poly(eq2.subs(r,rr),x,extension=sqrt(6))
    assert a.degree()==8 and b.degree()==10
    assert a.gcd(b)==Poly(x**4*(x-den)**4,x,extension=sqrt(6))
print("Both actual real embeddings give second pure scalar/mark gcd x^4(x-w)^4, collisions only.")
