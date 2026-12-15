#!/usr/bin/env python3
"""Dependent nonproportional means: singleton missing clock cannot be third."""
import sympy as sp
from pathlib import Path
from runpy import run_path
from math import isqrt
head=run_path(str(Path(__file__).resolve().parent/'sdirk16-triple-port.py'))
head["triple"].setup()
from witness import Ball, dot, hull, integ, peval, prod, replay_root

assert __debug__
r,c,z,X=sp.symbols('r c z X')
ev=lambda w:sp.Matrix([[w**j for j in range(4)]])
mu=lambda w:sp.Matrix([[c*w**(j+1)/(j+1)-w**j for j in range(4)]])
basis=[mu(r),mu(1),ev(r),ev(1)]
D=sp.factor(sp.Matrix.vstack(*basis).det())
assert sp.factor(D+c*c*r*r*(r-1)**4/24)==0
Z=(2*r-1)/(6*r-2)
N=[sp.factor(sp.Matrix.vstack(*[mu(z) if j==i else f for j,f in enumerate(basis)]).det().subs(z,Z)) for i in range(4)]
P=sp.factor(N[0]*N[3]*(Z-r)-N[2]*N[1]*(Z-1))
assert sp.factor(N[0]+c*c*(r-1)*(2*r-1)**2*(4*r-1)**3/(384*(3*r-1)**3)) == 0
J=lambda f:c*sp.integrate(f,(X,0,1))
W=[sp.factor((J(f)).subs(z,Z)) for f in
   ((X-z)*(X-1)/(r-z)/(r-1),(X-r)*(X-1)/(z-r)/(z-1),(X-r)*(X-z)/(1-r)/(1-z))]
ky=sp.factor(-N[1]*(Z-1)/(N[0]*(Z-r)))
kz=sp.factor(-N[1]*(r-1)/(D*(Z-r)))
H=sp.factor(ky*W[0]+kz*W[1]+W[2]-1)
def keep(v):
 p=sp.fraction(v)[0]
 known=[c,r,r-1,4*r-1,2*r-1,3*r-1,6*r*r-4*r+1]
 for f in known:
  while sp.rem(p,f,r,c)==0: p=sp.exquo(p,f,r,c)
 return sp.Poly(p,c,r).primitive()[1].as_expr()
P0,H0=map(keep,(P,H))
G=keep(sp.factor(sp.resultant(P0,H0,c)))
assert (sp.degree(P0,c),sp.degree(P0,r))==(2,8)
assert (sp.degree(H0,c),sp.degree(H0,r))==(1,7)
assert sp.degree(G,r)==12
poly=sp.Poly(G,r)
d=sp.Poly(H0,c).coeff_monomial(c)
e=sp.Poly(H0,c).coeff_monomial(1)
assert sp.gcd(sp.Poly(d,r),poly).degree()==0
iv=poly.intervals(eps=sp.Rational(1,10**25))
assert len(iv)==4 and all(m==1 for _,m in iv)
_,vp,wp,zp,gamma,_,_=replay_root(head["packet"]/"root.json")
ports=[1-gamma*x for x in (vp,wp,zp)]
Phead=hull(ports)
m=[integ(Phead,j)/gamma**j for j in range(7)]
one,zero=Ball.fromval(1),Ball.fromval(0)
M=lambda f:dot(m,f)
rlo=isqrt(2*Ball.unit**2)
assert rlo*rlo < 2*Ball.unit**2 < (rlo+1)**2
rt=Ball(rlo,rlo+1)
checked=0
def from_rational(a):
 return Ball.fromval(int(a.p))/int(a.q)
def enclose_poly(f, rr):
 coeff=[from_rational(a) for a in sp.Poly(f,r).all_coeffs()[::-1]]
 return peval(coeff,rr)
def enclose_zz(f, rr, cc):
 terms=sp.Poly(f,r,c).terms()
 return sum(from_rational(a)*rr**i*cc**j for (i,j),a in terms)
def enclose_fn(f, rr, cc):
 n,d=sp.fraction(f)
 return enclose_zz(n,rr,cc)/enclose_zz(d,rr,cc)
def mu_v(w,a):
 return peval([zero]+[u/(j+1) for j,u in enumerate(a)],w)-peval(a,w)
for (l,h),mult in iv:
 rr=Ball(from_rational(l).lo,from_rational(h).hi)
 assert all(not p.contains0() for p in (rr,rr-1,4*rr-1,2*rr-1,3*rr-1))
 cc=-enclose_poly(e,rr)/enclose_poly(d,rr)
 assert cc.hi<0
 y,z=rr*cc,enclose_fn(Z,rr,cc)*cc
 K1,K2=[enclose_fn(f,rr,cc) for f in (ky,kz)]
 assert all(not k.contains0() for k in (K1,K2))
 for a in (2-rt,2+rt):
  assert a.lo>0
  B5=hull([y,z,cc,one,a])
  extra=M([zero]+B5)/M(B5)
  live=[y,z,cc,one,a,extra]
  assert all(not (t-u).contains0() for i,t in enumerate(live) for u in live[:i])
  D=[M(hull(live[:i]+live[i+1:])) for i in range(6)]
  assert all(not t.contains0() for t in D)
  p0,p1=K1*D[0],K2*D[1]
  K=hull([y,z,cc]); assert mu_v(cc,K).contains0()
  for w,d0 in zip(live[3:],D[3:]):
   kw=(p0+(w-y)*(p1-p0)/(z-y))/d0
   gate = (y-cc)*K1*mu_v(w,K)-(w-cc)*kw*mu_v(y,K)
   assert not gate.contains0() and 16*min(abs(gate.lo),abs(gate.hi))>Ball.unit
   print("site c, a, w:",*[head["enclose"](x,6) for x in (cc,a,w)],
         "gate:",head["enclose"](gate,6))
   checked+=1
assert checked==24
print("Nonproportional weak mean: all twenty-four missing-third continuations excluded.")

# Structural fixture only. Its five-node hull supplies the sixth label
# by scalar precision; the reconstruction in the note sets S=I.
a,b=2-rt,2*one
Q=hull([a,b])
eta=2*one/3-2*(a-1)*(b-1)
assert not eta.contains0()
sites5=[one,zero,b,a,3*one]
B5=hull(sites5)
extra=M([zero]+B5)/M(B5)
xnodes=ports+[gamma*x for x in sites5+[extra]]
assert all(not (x-y).contains0() for i,x in enumerate(xnodes) for y in xnodes[:i])
weights=[integ(hull(xnodes[:i]+xnodes[i+1:]))/
         prod(x-y for j,y in enumerate(xnodes) if i!=j)
         for i,x in enumerate(xnodes)]
assert all(not w.contains0() for w in weights)
assert (4*rt-2).lo>0 and (2*a/eta).lo>0
JQ=[zero]+[co/(j+1) for j,co in enumerate(Q)]
failure=M(Q)-M(JQ)
assert not failure.contains0()
print("Nonproportional structural fixture only, failed paid primitive:",
      head["enclose"](failure,9))
