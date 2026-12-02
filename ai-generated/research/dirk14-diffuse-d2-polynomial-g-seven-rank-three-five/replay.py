#!/usr/bin/env python3
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from pathlib import Path
from types import FunctionType
import runpy
import sympy as S
from flint import arb,arb_poly,arb_mat,ctx
ctx.dps=225
B=lambda x:arb(str(x))
Z,I=B(0),B(1);Y=arb_poly([0,1])
def sn(x):
    if x>0:return 1
    if x<0:return -1
    raise AssertionError(("not strict",x))
def nz(x):sn(x);return x
def near(x):assert 0 in x and abs(x)<B("1e-37"),x
R=Path(__file__).resolve().parents[1]
pins={
    "dirk14-null-restore-fourth-delay-eight":"68b41efd622862bbfca81638c0df6e04702331336d33ffb9eba29e70a5663cb2",
    "dirk14-null-restore-fourth-delay":"ebc3fe9d21bed22eb4171212e8adba1f05ac2d73db0ea42e5097b1ac36f0cd8b",
    "dirk14-nine-old-latest-clean-restore":"aa7b8f666b9e1f9e8dedbb52aab77e2d35c5a66c94800c335c5238a91e6eaf3e",
}
for d,h in pins.items():
    p=R/d;m0=p/"SHA256SUMS";assert sha256(m0.read_bytes()).hexdigest()==h
    for v in m0.read_text().splitlines():
        h,n=v.split(maxsplit=1);assert sha256((p/n).read_bytes()).hexdigest()==h
def root(p,lo,hi,want,uniform=False):
    a,b=F(lo),F(hi);s=sn(p(B(a)));assert sn(p(B(b)))==-s
    while b-a>want:
        m=(a+b)/2;v=p(B(m))
        if 0 in v:
            assert uniform and b-a<F("1e-70")
            break
        if sn(v)==s:a=m
        else:b=m
    u=arb(str((a+b)/2),str((b-a)/2));nz(p.derivative()(u));return u
x,z=S.symbols("x z")
J=x**7-7*x**6/2+S.Rational(49,10)*x**5-7*x**4/2+S.Rational(35,26)*x**3-7*x*x/26+7*x/286-S.Rational(1,1430)
P=S.Poly(J,x)
assert all(S.integrate(x**(k+1)*(1-x)*J,(x,0,1))==0 for k in range(7))
Jnorm=S.integrate(x*(1-x)*J*J,(x,0,1));assert Jnorm>0
m=S.Poly(S.cancel(J/(x-S.Rational(1,2))),x)
assert m.is_monic and m.degree()==6
W=S.integrate(x*(1-x)*S.cancel((J-J.subs(x,z))/(x-z)),(x,0,1)).subs(z,x)
qq=S.Poly(S.rem(S.invert(W,J,x),m.as_expr(),x),x)
assert (qq*S.Poly(W,x)-1).rem(m).is_zero
A=lambda p:arb_poly([B(v)for v in S.Poly(p,x).all_coeffs()[::-1]])
M=A(m.as_expr())
h=arb_poly(list(map(B,("63","-1950","10075","-16250","8125"))))
rr=root(h,".72016",".72019",F("1e-113"))
pp,uu,vv=B("1/5"),1-rr,B("4/5")
ys=[Z,pp,rr,uu,vv]
a,s=B("9/5"),B("1/2")
anchor=1-a*s
def hull(ts):return prod((Y-v for v in ts),start=Y**0)
H=hull([anchor,*ys[1:]])
def red(p,n):
    f=[p[j]for j in range(max(p.degree()+1,6))]
    for j in range(len(f)-1,5,-1):
        a=f[j]
        for i in range(6):f[j-6+i]-=a*n[i]
    return f[:6]
cols=[red(H*Y**j,M)for j in range(6)]
mat=arb_mat([[col[i]for col in cols]for i in range(6)]);nz(mat.det())
V=mat.inv()*arb_mat([[B(qq.nth(i))]for i in range(6)])
E=arb_poly([V[i,0]for i in range(6)])
for q in red(H*E-A(qq.as_expr()),M):near(q)
theta=B("1e-14")
tail=M+theta*E
ff=[root(tail,l,r,F("1e-99"),True)for l,r in
    [(".05005",".05012"),(".16202",".16213"),(".31868",".31881"),
     (".68139",".68150"),(".83847",".83860"),(".94984",".94991")]]
xx=[*ys,I,B("1/2"),anchor,*ff]
assert len(xx)==14
for i,u in enumerate(xx):
    for v in xx[:i]:assert abs(u-v)>B(".037")
for v in [*ys[1:],anchor,*ff]:nz(M(v))
L=hull(xx)
II=[nz(hull([u for j,u in enumerate(xx)if j!=i]).integral()(1))for i in range(14)]
ww=[v/nz(L.derivative()(u))for u,v in zip(xx,II)]
for i in (1,2,3,4,7,8,9,10,11,12,13):near(M(xx[i])*II[i]-theta)
for j in range(16):
    near(sum((w*x**j for w,x in zip(ww,xx)),Z)-I/(j+1))
r16=sum((w*x**16 for w,x in zip(ww,xx)),Z)-I/17
assert r16>0;near(r16-B(Jnorm))
print("Eleven actual live cofactor contacts and fourteen signed separated scalar sites, exact through degree fifteen and strict size-seventeen scalar failure.")
G=(Y*M)*(pp**2/(6*M(pp)))
for u in ys:near(G(u)-u/150)
def dot(xs,ys):
    assert len(xs)==len(ys)
    return sum((x*y for x,y in zip(xs,ys)),Z)
def basis(xs):
    h=[]
    for i,u in enumerate(xs):
        t=hull([v for j,v in enumerate(xs)if i!=j]);h.append(t*(1/nz(t(u))))
    return h
def fit(xs,vs):
    assert len(xs)==len(vs)
    h=Y*0
    for p,v in zip(basis(xs),vs):h+=p*v
    return h
P={0:Y*0,1:Y*0,2:Y**0}
def tgt(j,u):return u**(j+1)/(j+1)+G(u)*P[j](u)
A0=[[Z],[pp/2,pp/2]]
def row(i):
    us=ys[:i+1];ts=[tgt(j,ys[i])for j in range(i+1)]
    return [dot([p[j]for j in range(i+1)],ts)for p in basis(us)]
A0.append(row(2))
def defv(j):
    return [(dot(row,[v**j for v in ys[:i+1]])-ys[i]**(j+1)/(j+1))/nz(G(ys[i]))
            for i,row in enumerate(A0)if i]
P[3]=fit(ys[1:3],defv(3))
HX=fit(ys[1:3],[pp/2,dot(A0[2],[G(u)for u in ys[:3]])/G(rr)])
A0.append(row(3))
P[4]=fit(ys[1:4],defv(4))
A0.append(row(4))
w=ww[:5]
raw=[[w[i]*a/w[j]for j,a in enumerate(row)]+[Z]*(4-i)for i,row in enumerate(A0)]
assert all(a==0 for i,row in enumerate(raw)for a in row[i+1:])
act=lambda f:[dot(a,f)for a in raw]
def inp(p):return [b*G(y)*p(y)for b,y in zip(w,ys)]
for j in range(5):
    for a,b in zip(act([w*y**j for w,y in zip(w,ys)]),[w*tgt(j,y)for w,y in zip(w,ys)]):near(a-b)
for a,b in zip(act(inp(Y**0)),inp(HX)):near(a-b)
S1=fit(ys[1:4],[a/(b*G(y))for a,b,y in zip(act(inp(Y))[1:4],w[1:4],ys[1:4])])
for a,b in zip(act(inp(Y)),inp(S1)):near(a-b)
for p0 in [P[3],HX-pp/2]:
    v=act(inp(p0))
    for a,b in zip(v,inp(p0[0]*HX+p0[1]*S1)):near(a-b)
print("Five literal reverse rows, all 25 original scalar comparisons, true G/H/D3 and true YG quadratic action. Three actual clock pads are independent.")
o=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
def newz(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return o["root"](p,"1.385","1.390",n)
u=o["old_guard"];u=FunctionType(u.__code__,{**u.__globals__,"root":newz})
zold=u(B("9/5"),B("1/2"),[*ys[1:],*ff]);assert B("1.385")<zold<B("1.390")
print("Canonical original old 72/200, rank and ten future divisor guards expanded on the same scalar geometry.")
print("No sixth, actual forward restore, other high marks or full ordinary width claim.")
