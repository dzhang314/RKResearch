#!/usr/bin/env python3
from fractions import Fraction as F
import sympy as s
from flint import arb,arb_poly,ctx
from exact_rows import calc,X,Y,Z,t
ctx.dps=150
Q=s.Rational
a,b,d=X,Y,Z
r,u,v=Q(2,3),Q(3,4),Q(4,3)
f,F5,S5,lin,res,HH,S0,P,A,h=calc(r,u,v,False)
p=s.Poly(1712421*a**3-486972*a*a+46764*a-2128,a)
assert p.is_irreducible
B=190269*a*a/93184+31671*a/46592+Q(19,416)
D=4779*a*a/637-381558*a/92365+Q(165832,356265)
def K(q):
    n,t=s.cancel(q).as_numer_denom()
    b=s.Poly(t,a)
    assert b.gcd(p).degree()==0
    return s.Poly(n,a).mul(b.invert(p)).rem(p).as_expr()
def n(q):return K(q.subs({b:B,d:D},simultaneous=True)) if hasattr(q,"subs") else K(s.S(q))
for f0 in (f,F5,S5):assert n(f0)==0
assert n(lin-D)==0
assert n(h.nth(1))!=0
ctx.dps=150
ab=lambda x:arb(str(x))
pv=arb_poly([ab(v)for v in p.all_coeffs()[::-1]])
l,h=F(".16410"),F(".16413")
assert pv(ab(l))<0<pv(ab(h))
while h-l>F("1e-105"):
    t0=(l+h)/2
    if pv(ab(t0))<0:l=t0
    else:assert pv(ab(t0))>0;h=t0
alar=arb(str((l+h)/2),str((h-l)/2))
assert pv.derivative()(alar)>0
ev=lambda p:arb_poly([ab(v)for v in s.Poly(p,a).all_coeffs()[::-1]])(alar)
ba,da=ev(B),ev(D)
assert ab(".21222")<ba<ab(".21224") and ab("-.01043")<da<ab("-.01040")
assert alar/ab(r)>ab(".246") and da/ab(v)<0
xs=list(map(s.S,[0,1,r,u,v]));gs=list(map(s.S,[0,Q(1,6),a,B,D]))
w=list(map(s.S,[1,-2,3,-4,5]))
T={j:[K(c)for c in A[j].subs({b:B,d:D},simultaneous=True)]for j in range(5)}
M=[[(w[i]/w[j])*T[i][j] if j<=i else 0 for j in range(5)]for i in range(5)]
pS={
    j:[K(c)for c in s.Poly(P[j].subs({b:B,d:D},simultaneous=True),t).all_coeffs()[::-1]]
    for j in range(5)}
def evp(cs,x):
    return sum(co*x**i for i,co in enumerate(cs))
for j in range(5):
    for i,xi in enumerate(xs):
        rt=w[i]*(xi**(j+1)/(j+1)+gs[i]*evp(pS[j],xi))
        assert K(sum(m*wj*y**j for m,wj,y in zip(M[i],w,xs))-rt)==0
for k,Q0 in enumerate([HH,S0]):
    for i,xi in enumerate(xs):
        rt=w[i]*gs[i]*n(Q0.subs(t,xi))
        assert K(sum(m*wj*y**k*g for m,wj,y,g in zip(M[i],w,xs,gs))-rt)==0
assert s.Poly(HH,t).degree()<=1 and s.Poly(S0,t).degree()<=2
print("Nonlinear real cubic and live original fifth pivot; all three genuine fourth/fifth equations pass by field division.")
print("Five signed literal local reverse rows: all 25 original scalar compares and the true G/YG action, with three independent pads.")
print("Local weights only; no full scalar attachment or width claim.")
