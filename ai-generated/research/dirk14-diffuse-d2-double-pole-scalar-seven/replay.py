#!/usr/bin/env python3
"""Exact Jacobi derivative kernel, certified real scalar rule, and original signed seven."""
from fractions import Fraction as Q0
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import sympy as S
from flint import arb, arb_poly, ctx
ctx.dps=230

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-double-pole-seven"
m=D/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="223597711bc38e57880787cf42631484bf21c9daf849b1698d302035d8783943"
for v in m.read_text().splitlines():
    h,p=v.split(maxsplit=1);assert sha256((D/p).read_bytes()).hexdigest()==h
sp=spec_from_file_location("exact_local_double_pole",D/"replay.py")
U=module_from_spec(sp)
with redirect_stdout(StringIO()) as out:sp.loader.exec_module(U)
assert out.getvalue()==(D/"expected.txt").read_text()

x,z=S.symbols("x z")
Q=S.Rational
def gp(n):
    if not n:return S.S.One,Q(1,2)
    A=S.Matrix([[Q(1,i+j+2)for j in range(n)]for i in range(n)])
    dd=A.inv()*S.Matrix([-Q(1,i+n+2)for i in range(n)])
    p=x**n+sum(a*x**i for i,a in enumerate(dd))
    assert all(S.integrate(x**(i+1)*p,(x,0,1))==0 for i in range(n))
    return p,S.integrate(x*p*p,(x,0,1))
basis=[gp(i)for i in range(8)]
kernel=sum(S.diff(x*p,x).subs(x,z)*p/h for p,h in basis[:6])
A=S.Matrix([[basis[7][0].subs(x,xx),basis[6][0].subs(x,xx),kernel.subs(x,xx)]
            for xx in [1,Q(2,3),Q(1,3)]])
p0=36036*z**5-75075*z**4+52800*z**3-14355*z**2+1280*z-23
assert S.cancel(A.det()+Q(476,10867437009)*p0)==0
ab=A[:2,1:].inv()*(-A[:2,0])
al,be=[S.cancel(a)for a in ab]
assert be!=0
P7=S.Poly(basis[7][0]+al*basis[6][0]+be*kernel,x)
assert P7.is_monic and P7.degree()==7
for xx in [1,Q(2,3),Q(1,3)]:
    rr=S.cancel(P7.eval(xx));n,d=rr.as_numer_denom()
    assert S.Poly(n,z).rem(S.Poly(p0,z)).is_zero
    assert S.Poly(d,z).gcd(S.Poly(p0,z)).degree()==0
for j in range(6):
    assert S.cancel(S.integrate(x**(j+1)*P7.as_expr(),(x,0,1))-be*(j+1)*z**j)==0

q=lambda x:arb(str(x))
I,O=q(1),q(0);Y=arb_poly([0,1])
def sn(a):
    if a>0:return 1
    if a<0:return -1
    raise AssertionError(("not strict",a))
def near(a):assert 0 in a and abs(a)<q("1e-41"), a
def hull(xs):
    p=Y**0
    for x in xs:p*=Y-x
    return p
def ap(p,v):return arb_poly([q(a)for a in reversed(S.Poly(p,v).all_coeffs())])
def box(a,b):return arb(str((a+b)/2),str((b-a)/2))
def root(p,lo,hi,uniform=False):
    lo,hi=Q0(lo),Q0(hi)
    sg=sn(p(q(lo)));assert sn(p(q(hi)))==-sg
    for _ in range(410):
        if hi-lo<Q0("1e-115"):break
        m=(lo+hi)/2
        v=p(q(m))
        if 0 in v:
            assert uniform
            break
        if sn(v)==sg:lo=m
        else:hi=m
    if uniform:assert hi-lo<Q0("1e-98")
    sn(p.derivative()(box(lo,hi)))
    return box(lo,hi)
Z=root(ap(p0,z),".12123",".12125")
eta=-Z
def evz(f):
    a,b=S.cancel(f).as_numer_denom()
    d=ap(b,z)(Z);sn(d)
    return ap(a,z)(Z)/d
Q7=arb_poly([evz(a)for a in P7.all_coeffs()[::-1]])
assert Q7.degree()==7
for x0 in [I,q("2/3"),q("1/3")]:near(Q7(x0))
ff=[root(Q7,*b,True)for b in [(".08984",".08986"),(".50654",".50657"),(".82098",".82102"),(".94260",".94264")]]
u=root(arb_poly([-4238,-7741,12415,4200]),".816",".817")
def val(n):return arb_poly([q(a)for a in n.p.coeffs()])(u)
ys=[val(y)for y in U.ys]
ns=[eta*y for y in ys]
B6=hull(ns[1:])
near((Y*B6).derivative()(Z))
sn((Y*B6).derivative().derivative()(Z))
allx=[*ns,I,q("2/3"),q("1/3"),*ff]
assert len(allx)==14
for i,a in enumerate([*allx,Z]):
    for b in [*allx,Z][:i]: assert abs(a-b)>q(".020")
L=hull(allx);R8=Y*Q7
for a in (L-B6*R8).coeffs():near(a)
C=[hull([y for j,y in enumerate(allx)if j!=i]).integral()(1)for i in range(14)]
theta=-evz(be)*Z*B6(Z);sn(theta)
for i in range(1,7):near(C[i]*(ns[i]-Z)**2-theta)
bw=[a/L.derivative()(y)for a,y in zip(C,allx)]
for b in bw:sn(b)
for j in range(14):near(sum((b*y**j for b,y in zip(bw,allx)),O)-I/(j+1))
r15=sum((b*y**14 for b,y in zip(bw,allx)),O)-I/15
sn(r15);near(r15+L.integral()(1))
print("A real isolated derivative-kernel quintic with four live simple real fillers and the exact three old roots.")
print("All fourteen signed scalar weights and moments, six true double-pole scalar cardinals, and strict size-fifteen scalar failure.")
kap=eta**3/theta;sn(kap)
def dot(a,b):
    assert len(a)==len(b)
    return sum((x*y for x,y in zip(a,b)),O)
def fit(xs,vs):
    P=Y*0
    for i,y in enumerate(xs):
        F=hull([x for j,x in enumerate(xs)if j!=i])
        P+=F*(vs[i]/F(y))
    return P
def LP(fp):return arb_poly([val(a)for a in fp])
cp=[ns[i]/C[i]for i in range(7)]
for a,b in zip(cp,U.cp):near(a-kap*val(b))
A0=[[val(a)for a in row]for row in U.rows]
w7=bw[:7]
raw=[[O]*7 for _ in range(7)]
for i,row in enumerate(A0):
    for j,a in enumerate(row):raw[i][j]=eta*w7[i]*a/w7[j]
assert all(raw[i][j]==0 for i in range(7)for j in range(i+1,7))
act=lambda f:[dot(row,f)/eta for row in raw]
G=[a*val(b)for a,b in zip(w7,U.gp)]
H=[a*val(b)for a,b in zip(w7,U.hs)]
for a,b,h in zip(act(G),G,H):near(a-b/2-h)
for j in range(7):
    oo=act([b*y**j for b,y in zip(w7,ys)])
    for i,a in enumerate(oo):near(a-w7[i]*val(U.tgt(j,U.ys[i])))
shapes=[U.Gn,U.mul(U.Y,U.Gn),U.Hn,U.Dn]
for q0,k in [(p,3)for p in shapes]+[([U.O]*j+[U.I],4)for j in range(4)]:
    inp=[b*val(c)*val(U.ev(q0,y))for b,c,y in zip(w7,U.cp,U.ys)]
    f=act(inp)
    near(f[0])
    coef=fit(ys[1:],[a/(b*c)for a,b,c in zip(f[1:],w7[1:],cp[1:])])
    for j in range(k+1,6):near(coef[j])
print("Actual signed seven and all 49 original scalar, four true grade-nine and four full grade-eight input-axis replays passed.")
print("No physical eighth, actual forward restoration or full ordinary order claimed.")
