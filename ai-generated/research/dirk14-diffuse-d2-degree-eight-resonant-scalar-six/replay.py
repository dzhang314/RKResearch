#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction
from hashlib import sha256
from io import StringIO
from itertools import permutations
from pathlib import Path
from types import FunctionType
import runpy,sys
from flint import arb,arb_mat,arb_poly,ctx
R=Path(__file__).resolve().parents[1]
pins={
    "dirk14-diffuse-d2-nonlinear-g-seven-resonant-local-seven":"a4dfb323961a9c5c2e735c1fdb10c0662436740539ab4cdc994381f5ef8d596f",
    "dirk14-null-restore-fourth-delay-eight":"68b41efd622862bbfca81638c0df6e04702331336d33ffb9eba29e70a5663cb2",
    "dirk14-null-restore-fourth-delay":"ebc3fe9d21bed22eb4171212e8adba1f05ac2d73db0ea42e5097b1ac36f0cd8b",
    "dirk14-nine-old-latest-clean-restore":"aa7b8f666b9e1f9e8dedbb52aab77e2d35c5a66c94800c335c5238a91e6eaf3e",
}
for k,s in pins.items():
    P=R/k;q=P/"SHA256SUMS";assert sha256(q.read_bytes()).hexdigest()==s
    for l in q.read_text().splitlines():
        h,f=l.split(maxsplit=1);assert sha256((P/f).read_bytes()).hexdigest()==h
P=R/next(iter(pins))
sys.path.insert(0,str(P))
with redirect_stdout(StringIO()) as c:U=runpy.run_path(str(P/"replay.py"))
assert c.getvalue()==(P/"expected.txt").read_text()
elt,Pp,K,Y0,fit,hull0=[U[k]for k in ("elt","pol","K","Y","fit","hull")]
ctx.dps=355
B=lambda x: x if isinstance(x,arb)else arb(str(x))
I,Z=B(1),B(0);Y=arb_poly([0,1])
def sn(x):
    if x>0:return 1
    if x<0:return -1
    raise AssertionError(("not strict",x))
def nz(x):sn(x);return x
def near(x):assert 0 in x and abs(x)<B("1e-25"),x
def dot(x,y):
    assert len(x)==len(y)
    return sum((a*b for a,b in zip(x,y)),Z)
def hull(xs):
    p=Y**0
    for x in xs:p*=Y-x
    return p
Q=Fraction
def root(p,l,r,w=Q("1e-82")):
    l,r=Q(l),Q(r);s=sn(p(B(l)));assert sn(p(B(r)))==-s
    while r-l>w:
        x=(l+r)/2;y=p(B(x))
        if 0 in y:assert r-l<10000*w;break
        if sn(y)==s:l=x
        else:r=x
    v=B(l).union(B(r));nz(p.derivative()(v));return v
# Refine exactly the same unique local cubic embedding, since the signed
# degree-seven modulus inverse uses stronger cancellation than local rows.
alpha=root(arb_poly([-2128,46764,-486972,1712421]),".16410",".16413",Q("1e-145"))
assert U["U"]["alar"].contains(alpha)
def wb(v):
    z=Z
    for a in v.to_list():z=z*alpha+B(a)
    return z
def ap(p):return arb_poly([wb(x)for x in p.rep.to_list()[::-1]])
hh=-elt(1)/elt(10);h=B("-1/10");s=B("-41/50")
ys=U["ys"][:6];gs=U["gs"][:6]
ps=[h*x for x in map(wb,ys)]
Hw=hull0([hh*y for y in ys[1:]])
Tw=fit([hh*y for y in ys[1:]],[elt(6)*g/y for g,y in zip(gs[1:],ys[1:])])
assert Hw.degree()==5 and Tw.degree()==4
mom=lambda q,n:sum((u/elt((j+n+2)*(j+n+3))for j,u in enumerate(q.rep.to_list()[::-1])),K.zero)
ffs=[Y0*Hw,Hw,Tw,Y0**2*Hw]
coef=[[Pp(K.to_sympy(mom(r,j+1)))-Y0.mul_ground(mom(r,j))for r in ffs]for j in range(4)]
det=Pp(0)
for p in permutations(range(4)):
    term=Pp((-1)**sum(p[i]>p[j]for i in range(4)for j in range(i+1,4)))
    for i,k in enumerate(p):term*=coef[i][k]
    det+=term
assert det.degree()==4
b=root(ap(det),".50110",".50112",Q("1e-118"))
Mg=arb_mat([[ap(r)(b)for r in row[:3]]for row in coef[:3]])
nz(Mg.det())
x=Mg.inv()*arb_mat([[-ap(row[-1])(b)]for row in coef[:3]])
u,v,C=[x[i,0]for i in range(3)]
assert B("9.93e-6")<C<B("9.94e-6")
m=ap(Hw)*(Y**2+u*Y+v)+C*ap(Tw)
FF=(Y-b)*m
assert m.degree()==7 and FF.degree()==8
def wm(p):return (Y*(1-Y)*p).integral()(I)
for i in range(4):near(wm(FF*Y**i))
nz(m(b));nz(FF.derivative()(b));near(m(h)-C)
gav=lambda y:y*m(h*y)/(6*C)
for x,y in zip(map(wb,gs),map(wb,ys)):near(gav(y)-x)
print("Exact quartic old clock, live 3×3 shadow construction, all four true Jacobi moments and five literal proper heights for global degree-eight g.")

W=arb_poly([sum((FF[k]*I/((k+1-j)*(k+2-j))for k in range(j+1,9)),Z)for j in range(8)])
H4=hull(ps[1:5]);lam=1+Y*(s/h)
def rem(p):
    f=[p[i]for i in range(max(7,p.degree()+1))]
    for j in range(len(f)-1,6,-1):
        v=f[j]
        for i in range(7):f[j-7+i]-=v*m[i]
    return f[:7]
xs=[rem(Y**i*W*H4)for i in range(7)]
M=arb_mat([[xs[j][i]for j in range(7)]for i in range(7)])
nz(M.det())
v=M.inv()*arb_mat([[I],[s/h],[Z],[Z],[Z],[Z],[Z]])
E=arb_poly([v[i,0]for i in range(7)])
for t in rem(W*H4*E-lam):near(t)
x6=ps[-1]
Theta=nz(-m(x6)/nz(E(x6)))
assert B("1.89e-15")<Theta<B("1.90e-15")
L=m+Theta*E
near(L(x6));nz(L.derivative()(x6))
box=[("-.97102","-.97097"),("-.12093","-.12088"),("-.04380","-.04373"),
     (".24114",".24120"),(".74148",".74153"),(".91862",".91868")]
xx=[root(L,l,r)for l,r in box]
poles=[root(m,l,r)for l,r in [("-1.01411","-1.01403"),("-.13487","-.13481"),
        ("-.12122","-.12116"),("-.04970","-.04964"),(".24114",".24120"),
        (".74148",".74153"),(".91862",".91868")]]
for z in poles:nz(W(z))
X=[*ps,I,b,*xx];assert len(X)==14
for j,x in enumerate(X):
    assert abs(lam(x))>B(".0086")
    for z in X[:j]:assert abs(x-z)>B(".0083")
    if j not in (0,6,7):nz(m(x))
Phi=H4*L
for z in rem(W*Phi-Theta*lam):near(z)
Omega=hull(X)
II=[nz(hull([z for i,z in enumerate(X) if i!=j]).integral()(I))for j in range(14)]
w=[u/nz(Omega.derivative()(v))for u,v in zip(II,X)]
assert all(abs(t)>B("5e-13")for t in w)
for j,x in enumerate(X):
    if j not in (0,6,7):near(II[j]*m(x)-Theta*lam(x))
for j in range(14):near(dot(w,[x**j for x in X])-I/(j+1))
df=nz(dot(w,[x**14 for x in X])-I/15)
assert B("2.84e-7")<df<B("2.86e-7")
near(df-wm(FF*Y**4))
print("Actual nonzero affine rule with fourteen separated live signed weights, all eleven physical contacts, all scalar degree-thirteen moments and strict size-fifteen defect.")

w6=w[:6];z=list(map(wb,ys));gh=list(map(wb,gs))
A=[[wb(t)for t in row]for row in U["A"][:6]]
raw=[[h*w6[i]*q/nz(w6[j])for j,q in enumerate(row)]+[Z]*(5-i)for i,row in enumerate(A)]
L5=hull(z[1:])
lamb=lambda x:nz(1+s*x)
V=ap(U["Q2"]);VB=[ap(U["H"]),ap(U["S0"]),None]
for i,r in enumerate(raw):
    assert all(t==0 for t in r[i+1:])
    for j,P0 in enumerate(U["ps"]):
        near(dot(r,[w0*y**j for w0,y in zip(w6,z)])/h-w6[i]*(z[i]**(j+1)/(j+1)+gh[i]*ap(P0)(z[i])))
    for j,Q0 in enumerate(VB):
        v=Q0(z[i])if j<2 else V(z[i])-s*V[4]*L5(z[i])/lamb(z[i])
        near(dot(r,[w0*g*y**j for w0,g,y in zip(w6,gh,z)])/h-w6[i]*gh[i]*v)
o=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
def oldroot(f,l,r,n):
    assert (l,r)==("1.54","1.555")
    return o["root"](f,"1.2590","1.2591",n)
old=FunctionType(o["old_guard"].__code__,{**o["old_guard"].__globals__,"root":oldroot})
sa=I-b;xa=xx[3]
assert B("1.2590")<old((I-xa)/sa,sa,[*ps[1:],*xx[:3],*xx[4:]])<B("1.2591")
print("Original 36 scalar and 18 marked raw comparisons at the actual negative dilation; old 72/200 and all eligible restore divisors passed.")
print("No seventh on this scalar rule, actual forward restore, D7 old transfer or full order result.")
