"""Exact virtual-y early ingress, real polar branch, and next scalar/mark collision."""
from pathlib import Path
from runpy import run_path
from sympy import (Poly, QQ, Rational, cancel, factor, fraction, integrate, interpolate,
                   invert, rem, symbols, together)

u,x,t,s=symbols("u x t s")
beta=3*(u-2)*(u-1)
su=u**3/(36*(u-1))
nu=-(2*u-1)/(36*(u-2)*(u-1))
C=t*(t-1)*(t-u)
J=lambda p,z:integrate(p,(t,0,z))


def ck(a,b=0):
    assert cancel(a-b)==0


def ip(pairs):
    return cancel(interpolate(pairs,t))


L0=ip([(0,0),(1,nu),(u,su)])
Q0=ip([(1,-J(t*C,1)/nu),(u,-J(t*C,u)/su)])
R0=ip([(1,J(L0,1)/nu),(u,J(L0,u)/su)])
l=cancel(Q0.subs(t,x)-beta*x)
n=J((t-x)*C,x)
Cval=C.subs(t,x)
Lx=L0.subs(t,x)
G=Poly(cancel(J(L0,x)+(s-Lx)*(J(C,x)+beta*s)/Cval-s*R0.subs(t,x)),s)
d=u*u-4*u+1
pol=u*u-3*u+1
e=5*u*u-14*u+5
v=-u*(u+1)/d
sv=-u**3*(u+1)**2*(2*u-1)*e/(36*(u-1)*d**4)
ck(G.nth(0)*l*l-G.nth(1)*n*l+G.nth(2)*n*n,
   3*x**3*(x-u)*(u-1)*(x-1)*(d*x+u*(u+1))**2/(100*(u-2)*(2*u-1)**2))
ck(l.subs(x,v),9*u*(u-1)*(u+1)*pol/(5*(2*u-1)*d))
ck(n.subs(x,v)+l.subs(x,v)*sv)


def polred(p):
    a,b=fraction(cancel(p))
    return rem(rem(a,pol,u)*invert(b,pol,u),pol,u)


g=Poly(G.as_expr().subs(x,v),s)
for j in range(3):
    ck(polred(g.nth(j)-Poly((33-12*u)*(s-sv)**2/5,s).nth(j)))
assert Poly(33-12*u,u).gcd(Poly(pol,u)).degree()==0
ck(polred(su+u*nu))
ck(polred(sv+5*(nu+su)))
print("Exact second exterior ingress, live prior guards and true polar square/height balance.")

L3=ip([(0,0),(1,nu),(u,su),(v,sv)])
C4=(t-v)*C
T4=Q0+(1+u)*beta
F=beta*Poly(L3,t).nth(3)-R0
Q4=beta*Poly(C4,t).nth(3)+T4
k=u*(u+1)*(u*u-u+1)/(48*(u-2)**2*(u-1)*(2*u-1)*d)
R=cancel((J(C4,t)+L3*Q4)/C4)
ck(J(L3,t)+L3*F,k*C4)
assert Poly(R,t).degree()<=1
ck(F*R-k*Q4,-t*(d*t+u*(u+1))/(10*(u-2)*(2*u-1)))
for a,b,c,gc in [(1,u,v,1),(u,1,v,1),(v,1,u,pol)]:
    r1,r2=[together(q0).as_numer_denom()[0] for q0 in [b+c-a,5*b*c-a*a]]
    assert Poly(r1,u).gcd(Poly(r2,u)).monic()==Poly(gc,u,domain=QQ)
print("The actual effective third contact forces a collision at the next distinct label; only the balanced polar repeat is possible.")
base=Path(__file__).resolve().parent.parent
run_path(str(base/"dirk14-eight-old-one-local-axis-lobatto-repeat-cap"/"replay.py"),run_name="__main__")
