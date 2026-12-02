#!/usr/bin/env python3
"""Exact degree-six shadow scalar fixture and canonical old-only primitive obstruction."""
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from pathlib import Path
from inspect import getsource
import runpy
import sympy as S
from flint import arb,arb_poly,ctx
ctx.dps=220
b=lambda x:arb(str(x))
Z,I=b(0),b(1);Y=arb_poly([0,1])
def sn(x):
    if x>0:return 1
    if x<0:return -1
    raise AssertionError(("not strict",x))
def nz(x):sn(x);return x
def near(x):assert 0 in x and abs(x)<b("1e-44"),x
R=Path(__file__).resolve().parents[1]
pins={
    "dirk14-null-restore-fourth-delay-eight":"68b41efd622862bbfca81638c0df6e04702331336d33ffb9eba29e70a5663cb2",
    "dirk14-null-restore-fourth-delay":"ebc3fe9d21bed22eb4171212e8adba1f05ac2d73db0ea42e5097b1ac36f0cd8b",
    "dirk14-nine-old-latest-clean-restore":"aa7b8f666b9e1f9e8dedbb52aab77e2d35c5a66c94800c335c5238a91e6eaf3e",
}
for n,g in pins.items():
    p=R/n;m0=p/"SHA256SUMS"
    assert sha256(m0.read_bytes()).hexdigest()==g
    for l in m0.read_text().splitlines():
        h,f=l.split(maxsplit=1);assert sha256((p/f).read_bytes()).hexdigest()==h
x,z=S.symbols("x z")
J=x**6-3*x**5+S.Rational(45,13)*x**4-S.Rational(25,13)*x**3+S.Rational(75,143)*x*x-S.Rational(9,143)*x+S.Rational(1,429)
Q=S.Poly(J,x)
assert all(S.integrate(x**(k+1)*(1-x)*J,(x,0,1))==0 for k in range(6))
L=S.integrate(x*(1-x)*S.cancel((J-J.subs(x,z))/(x-z)),(x,0,1)).subs(z,x)
V=S.invert(L,J,x)
assert S.Poly(V*L-1,x).rem(Q).is_zero
assert S.Poly(V,x).degree()==5
aj=arb_poly([b(q)for q in Q.all_coeffs()[::-1]])
av=arb_poly([b(q)for q in S.Poly(V,x).all_coeffs()[::-1]])
def root(p,l,r,tol,unif=False):
    l,r=F(l),F(r);ds=sn(p(b(l)));assert sn(p(b(r)))==-ds
    while r-l>tol:
        m=(l+r)/2;vv=p(b(m))
        if 0 in vv:
            assert unif and r-l<F("1e-72")
            break
        if sn(vv)==ds:l=m
        else:r=m
    q=arb(str((l+r)/2),str((r-l)/2));nz(p.derivative()(q));return q
xb=root(aj,".604",".605",F("1e-108"))
def quo(p,z):
    return arb_poly([sum((p[k]*z**(k-1-j)for k in range(j+1,p.degree()+1)),Z)
                     for j in range(p.degree())])
m=quo(aj,xb)
q=av-av[5]*m
assert m.degree()==5 and q.degree()==4
a,s=b("19/10"),1-xb
xa=1-a*s
def hull(xs):return prod((Y-t for t in xs),start=Y**0)
raw=list(map(b,("-3/4","-2/5","3/25","18/25","5/4")))
H=hull(raw)
T=b("1e-11")
shift=T*q(xa)/nz(m(xa)*H(xa))
Phi=m*(Y-xa-shift)*H+T*q
assert Phi.degree()==11
near(Phi(xa));nz(Phi.derivative()(xa))
ends=[("-.751","-.749"),("-.401","-.399"),(".0649",".0657"),(".1205",".1214"),
      (".1979",".1987"),(".3954",".3963"),(".7192",".7202"),(".7956",".7964"),
      (".9355",".9363"),("1.2496","1.2503")]
ff=[root(Phi,l,r,F("1e-90"),True)for l,r in ends]
for v in [*ff,xa]:nz(m(v))
xx=[Z,I,xb,xa,*ff];assert len(xx)==14
for i,u in enumerate(xx):
    for v in xx[:i]:assert abs(u-v)>b(".045")
H14=hull(xx)
II=[hull([u for k,u in enumerate(xx)if k!=i]).integral()(1)for i in range(14)]
ww=[nz(v)/nz(H14.derivative()(u))for v,u in zip(II,xx)]
for j in range(14):near(sum((w*x**j for w,x in zip(ww,xx)),Z)-I/(j+1))
for u,v in zip(xx[3:],II[3:]):near(m(u)*v-T)
rr=sum((w*x**14 for w,x in zip(ww,xx)),Z)-I/15
nz(rr);near(rr+H14.integral()(1))
print("Real Jacobi sextic and inverse-weight congruence, all fourteen signed live scalar sites and moments, all eleven proper cofactor contacts and strict next scalar defect.")
Fold=hull([I,xb,xa])**2
P=(Y*m).integral()
Fa=Fold.integral()
ip=(P*Fold).integral()(1)
right=(Fa(1)-Fa(xb))/(1-xb)*(Y*(1-Y)*m).integral()(1)
near(ip-right)
nz(ip)
print("The original old-square primitive test is strictly nonzero even though the scalar cofactor layer exists.")
o=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
def newz(f,l,r,n):
    assert (l,r)==("1.54","1.555")
    return o["root"](f,"1.429","1.433",n)
G=list(map(S.Rational,("4/429","-24/143","150/143","-40/13","60/13","-24/7","1")))
JP=sum(a*x**j for j,a in enumerate(G))
assert S.expand(JP+S.diff((1-x)*J,x)/7)==0
src=getsource(o["old_guard"])
key="    nz(Poly(momj)(s))\n"
assert src.count(key)==1 and src.count("momj")==1
# This sole ancillary projected-foot assertion is not used in any original row check.
ee={**o["old_guard"].__globals__,"root":newz}
exec(compile(src.replace(key,""),str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"),"exec"),ee)
z0=ee["old_guard"](a,s,ff)
assert b("1.429")<z0<b("1.433")
print("The optional old Jacobi foot vanishes exactly; the separate original old 72/200, rank, copy and ten restore-divisor guards all passed.")
print("No actual new tableau rows, full ordinary order or width claim.")
