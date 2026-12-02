#!/usr/bin/env python3
from fractions import Fraction as F
from hashlib import sha256
from math import comb,prod
from pathlib import Path
from types import FunctionType
import runpy
import sympy as S
from flint import arb, arb_poly, arb_mat, ctx
ctx.dps=210
def b(x):return x if isinstance(x,arb) else arb(str(x))
I,Z=b(1),b(0);Y=arb_poly([0,1])
def sn(x):
    if x>0:return 1
    if x<0:return -1
    raise AssertionError(("not strict",x))
def nz(x):sn(x);return x
def near(x):assert 0 in x and abs(x)<b("1e-38"),x
R=Path(__file__).resolve().parents[1]
pins={
    "dirk14-diffuse-d2-quintic-nonzero-shift-gate":"5c4c64b1f77df194175d97e99ad886a18af29bb27bdf56e876c79fcb194455b9",
    "dirk14-null-restore-fourth-delay-eight":"68b41efd622862bbfca81638c0df6e04702331336d33ffb9eba29e70a5663cb2",
    "dirk14-null-restore-fourth-delay":"ebc3fe9d21bed22eb4171212e8adba1f05ac2d73db0ea42e5097b1ac36f0cd8b",
    "dirk14-nine-old-latest-clean-restore":"aa7b8f666b9e1f9e8dedbb52aab77e2d35c5a66c94800c335c5238a91e6eaf3e",
}
for d,h in pins.items():
    p=R/d;m=p/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==h
    for l in m.read_text().splitlines():
        h,n=l.split(maxsplit=1);assert sha256((p/n).read_bytes()).hexdigest()==h
class D:
    def __init__(self,x,d=None):self.x=b(x);self.d=[Z]*4 if d is None else d
    def __neg__(x):return D(-x.x,[-u for u in x.d])
    def __add__(x,y):
        y=co(y);return D(x.x+y.x,[a+b for a,b in zip(x.d,y.d)])
    __radd__=__add__
    def __sub__(x,y):return x+-co(y)
    def __rsub__(x,y):return co(y)+-x
    def __mul__(x,y):
        y=co(y);return D(x.x*y.x,[a*y.x+x.x*b for a,b in zip(x.d,y.d)])
    __rmul__=__mul__
    def __truediv__(x,y):
        y=co(y);nz(y.x)
        z=x.x/y.x
        return D(z,[(a-z*b)/y.x for a,b in zip(x.d,y.d)])
    def __rtruediv__(x,y):return co(y)/x
    def __pow__(x,n):
        y=D(1)
        for _ in range(n):y*=x
        return y
def co(x):return x if isinstance(x,D) else D(x)
V=S.Matrix([[S.Rational(1,i+j+2)for j in range(7)]for i in range(7)])
W=V.inv()
assert V*W==S.eye(7)
WW=[[str(W[i,j])for j in range(7)]for i in range(7)]
j6=list(map(F,("4/429","-24/143","150/143","-40/13","60/13","-24/7","1")))
mo=[sum(j6[j]*comb(j,k)for j in range(k,7))*F((-1)**k,k+1)for k in range(7)]
def pe(poly,x):
    t=0
    for y in poly[::-1]:t=t*x+y
    return t
def cf(z,h):
    ss=[(4*z-1)/(z-1),2,3,-4*(z-1),10*(z-1)**2/(z+2),
        -60*(z-1)**3/((z+2)*(4*z+5)),70*(z-1)**4/((z+1)*(z+2)*(4*z+5))]
    v=[e*h**j for j,e in enumerate(ss)]
    return [sum(v[j]*co(W[j])for j in range(7))for W in WW]
def oldf(p,q):
    s=1-q;a=(1-p)/s
    ll=(7*a*a-7*a+2)/210
    la=a**5*(2*a*a-7*a+7)/210
    return sum((la-ll*a**(k+1))*co(c)*s**k for k,c in enumerate(mo))
def eqs(v):
    z,h,p,q=v
    c=cf(z,h)
    return [pe(c,1),pe(c,p),pe(c,q),oldf(p,q)]
c0=[
    "0.469014009128671185361888526801651639650547548503730757029059705749803893544918",
    "1.3286494931681644942278665461720100158681662692768775406888958250456874670434",
    "0.0757220817139874100184330547845428501716286748447088285817729798687815067386014",
    "0.529043449455175397424573262179070304852397019267856985328377609927617143053381",
]
BB=[
    ["-.0004077757198161580754793963458348074671","-.0005569095479675216424474823578709721273",
     "-.00001033624116602519998148130885405238621","229999.2595741568308751997011175105642"],
    ["-.001204144397971127577643603771217735451","-.001822351246801698598311776457792801995",
     "-.00003382283899583559728556586019492977","752616.7202162530872919528563591409786"],
    ["-.00000008674050872781602330714203249019047",".00000003910393216790294902284375752357257",
     "-.0000001902918855307763057962598144508","4234.323877707987786148163256086007010"],
    [".00003897794127052648286062851337950334","-.00001757184496427092808905952689688704",
     ".000085510058071607750125725311753250997","7257.033652742987783694004642761355229"],
]
B=arb_mat([list(map(b,r))for r in BB])
nz(B.det());rho=b("1e-65")
q0=[arb(c,"1e-65")for c in c0]
J=arb_mat([x.d for x in eqs([D(x,[b(int(i==j))for j in range(4)])
                             for i,x in enumerate(q0)])])
F0=arb_mat([[x.x]for x in eqs(list(map(D,c0)))])
Id=arb_mat([[b(int(i==j))for j in range(4)]for i in range(4)])
C=Id-B*J;dr=B*F0
assert all(sum((abs(C[i,j])for j in range(4)),Z)<b("1e-25")for i in range(4))
assert all(abs(dr[i,0])+rho*b("1e-25")<rho for i in range(4))
z,eta,xa,xb=q0
assert b(".469013")<z<b(".469015") and b("1.32864")<eta<b("1.32866")
cc=[v.x for v in cf(D(z),D(eta))]
nz(cc[-1]);Q=arb_poly(cc)*(I/cc[-1])
def box(a,b0):return arb(str((a+b0)/2),str((b0-a)/2))
def iso(p,a,b0):
    a,b0=F(a),F(b0);s=sn(p(b(a)));assert sn(p(b(b0)))==-s
    while b0-a>F("1e-63"):
        m=(a+b0)/2;u=p(b(m))
        if 0 in u:
            assert b0-a<F("1e-54")
            break
        if sn(u)==s:a=m
        else:b0=m
    v=box(a,b0);nz(p.derivative()(v));return v
ff=[iso(Q,*d)for d in [(".26328",".26331"),(".77690",".77694"),(".93080",".93083")]]
for v in [I,xa,xb]:near(Q(v));nz(Q.derivative()(v))
a=(1-xa)/(1-xb);s=1-xb
assert b("1.962")<a<b("1.963") and b(".4709")<s<b(".4710")
t=(1-z)/(2*z+1)
lam=nz(-(2*z+1)*(4*z-1)/((z-1)*(8*z+1)))
r0=nz((2*z+1)/(8*z+1))
theta=nz(eta/(r0*cc[-1]))
print("Outward Banach contraction proved the genuine scalar endpoint and both original old distinguished clocks; three more real simple fillers.")
# The six illustrative proper head clocks are freely selectable at the scalar layer.
ys=list(map(b,("1/8","7/16","2/3","-1/2","-3/4","6/5")))
def hull(ts):return prod((Y-e for e in ts),start=Y**0)
Phi=hull(ys)
ell=[z,-z*(4*z-1)/(z+2),z*(4*z-1)*(z*z+11*z-3)/((z+2)*(4*z+5)),
     -z*(4*z-1)*(7*z**3+23*z*z-14*z+2)/((z+1)*(z+2)*(4*z+5))]
rr=[I,-I,*ell];iv=[I]
for j in range(1,6):iv.append(-sum((rr[k]*iv[j-k]for k in range(1,j+1)),Z))
M=arb_poly([sum((Phi[k+j+1]*v for j,v in enumerate(iv)),Z)for k in range(6)])
near(M[5]-1)
actual=[M(y)for y in ys]+[M(t)-lam*Phi(t)]
for v in actual:nz(v)
for w in [t,z,z+1,z+2,4*z+5,2*z+1,5*z+1,8*z+1,z-1,4*z-1,Phi(t)]:nz(w)
xx=[eta*y for y in [*ys,t]]
allx=[Z,*xx,I,xa,xb,*ff]
assert len(allx)==14
for i,u in enumerate(allx):
    for v in allx[:i]:assert abs(u-v)>b(".038")
L=hull(allx)
II=[hull([b for j,b in enumerate(allx)if j!=i]).integral()(1)for i in range(14)]
ww=[nz(v)/nz(L.derivative()(u))for v,u in zip(II,allx)]
for w in ww:nz(w)
for i in range(14):
    near(sum((w*x**i for w,x in zip(ww,allx)),Z)-I/(i+1))
for i,v in enumerate(actual,1):near(II[i]-theta*eta**5*v)
r15=sum((w*x**14 for w,x in zip(ww,allx)),Z)-I/15
nz(r15);near(r15+L.integral()(1))
print("Fourteen all-live separated scalar weights, all fourteen moments, seven exact true cofactor contacts, and strict next scalar defect.")
o=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
near(o["old_poly"](a)(s))
def newz(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return o["root"](p,"1.456","1.460",n)
og=o["old_guard"];og=FunctionType(og.__code__,{**og.__globals__,"root":newz})
v=og(a,s,ff)
assert b("1.456")<v<b("1.460")
sig=(Y*(Y-1)*(Y-a))**2
near(sig(a));near(sig.derivative()(a))
for u in ff:nz(sig.derivative()((1-u)/s))
print("Actual original old 72 reads/200 profiles and rank/copy pivots replayed, with one null and three eligible nonzero restore divisors.")
print("This is a scalar attachment only; the six selected illustrative head clocks have not been joined to eight actual raw rows.")
