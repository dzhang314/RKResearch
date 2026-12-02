#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from itertools import permutations
from pathlib import Path
from types import FunctionType,SimpleNamespace
import runpy
from flint import arb,arb_mat,arb_poly,ctx

R=Path(__file__).resolve().parent.parent
path=R/"dirk14-diffuse-d2-degree-eight-resonant-scalar-six"
man=path/"SHA256SUMS"
assert sha256(man.read_bytes()).hexdigest()=="a52f693979e809fefbaaf0d69590394d925f42494050e6fda2f4ee94635f37c2"
for ln in man.read_text().splitlines():
    h,f=ln.split(maxsplit=1)
    assert sha256((path/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as log:
    U=runpy.run_path(str(path/"replay.py"))
assert log.getvalue()==(path/"expected.txt").read_text()
ctx.dps=355
B,I,Z,Y=[U[n] for n in ("B","I","Z","Y")]
root,nz,sn,hull,dot,ap,wb=[U[n] for n in ("root","nz","sn","hull","dot","ap","wb")]
v=U["U"]
ys0,gs0=v["ys"][:6],v["gs"][:6]
ys,gs=list(map(wb,ys0)),list(map(wb,gs0))
T4=arb_poly.interpolate(ys[1:],[6*g/y for g,y in zip(gs[1:],ys[1:])])
r0,e,H,S,Q2,U0,Ue=map(ap,[v[k] for k in ("r","e","H","S0","Q2","U0","Ue")])
J0,Je=r0.integral(),e.integral()
r2=v["fit"](ys0,[g*y*y for g,y in zip(gs0,ys0)])
U2,J2=ap(v["Q2"]-v["P"](r2)),ap(r2.integrate())
q4=nz(Q2[4])
F6=hull(ys)
L5=hull(ys[1:])
t6=ys[-1]
def small(t):
    assert 0 in t and abs(t)<B("1e-23"),t
def scale(p,a):
    return arb_poly([p[i]*a**i for i in range(p.degree()+1)])
def mom(p):
    return p.integral()(I)
def wm(p):
    return mom(Y*(1-Y)*p)
def divmon(p,m):
    f=p.coeffs(); d=m.degree()
    q=[Z]*max(0,len(f)-d)
    if len(f)<d:f+=[Z]*(d-len(f))
    for j in range(len(f)-1,d-1,-1):
        w=f[j];q[j-d]=w
        for i in range(d):f[j-d+i]-=w*m[i]
    return arb_poly(q),f[:d]
perms=[(p,(-1)**sum(p[j]>p[i]for j in range(4)for i in range(j+1,4)))
       for p in permutations(range(4))]
def quartic(h):
    x=[h*t for t in ys[1:]]
    H5,H4=hull(x),hull(x[:4])
    T=scale(T4,I/nz(h))
    fs=[Y*H5,H5,T,Y**2*H5]
    co=[[arb_poly([wm(q*Y**(j+1)),-wm(q*Y**j)])for q in fs]for j in range(4)]
    d=arb_poly()
    for p,s in perms:
        c=arb_poly([s])
        for j,i in enumerate(p):c*=co[j][i]
        d+=c
    nz(d[4])
    return co,d,H5,H4,T
def shadow(h,b,q):
    co,_,H5,H4,T=q
    M=arb_mat([[p(b) for p in row[:3]]for row in co[:3]])
    nz(M.det())
    u,v,C=list(M.solve(arb_mat([[-row[3](b)]for row in co[:3]])))
    nz(C)
    m=H5*(Y**2+u*Y+v)+C*T
    F=(Y-b)*m
    # The exact shape determinant and affine solve give all four moments.
    for j in range(4):small(wm(F*Y**j))
    g=Y*scale(m,h)*(I/(6*C))
    for t,z in zip(ys,gs):small(g(t)-z)
    W=arb_poly([sum((F[k]*I/((k+1-j)*(k+2-j))for k in range(j+1,9)),Z)for j in range(8)])
    a=[divmon(Y**i*W*H4,m)[1]for i in range(7)]
    E0m=arb_mat([[row[i]for row in a]for i in range(7)])
    nz(E0m.det())
    E0=arb_poly(list(E0m.solve(arb_mat([[I]]+[[Z]]*6))))
    for v in divmon(W*H4*E0-1,m)[1]:small(v)
    t,rd=divmon(g*Ue-Je,F6)
    nz(t[4])
    for v in rd:small(v)
    return SimpleNamespace(m=m,F=F,W=W,E=E0,C=C,g=g,H4=H4,t=t,b=b,h=h)
def contact(z,y):
    g=z.g(y); x=z.h*y; x6=z.h*t6
    de=g*U2(y)-J2(y); f=q4*L5(y)
    numerator=y*f*z.E(x)/(6*z.C)-(g*f+(t6-y)*de)*z.E(x6)/nz(z.m(x6))
    return numerator/nz(F6(y)),de,nz(g*f-y*de)
bt=(".19700",".19702")
yt=("-3.43839","-3.43835")
acc=Q("1e-129")
def central(h):
    q=quartic(h); b=root(q[1],*bt,acc)
    z=shadow(h,b,q)
    y=root(z.t,*yt,Q("1e-113"))
    return z,y
ce=Q("-0.26138257466417117977577937397523648006805255760513345341346044313882291694694842159961123535")
e=Q("1e-84")
lo,hi=ce-e,ce+e
signals=[]
for eta in (lo,hi):
    z,y=central(B(eta))
    val=contact(z,y)[0]
    signals.append(sn(val))
assert signals[0]*signals[1]==-1
cen,yc=central(B(ce))
def lift(p,a,eps,l,r):
    z=a+arb(0,B(eps).upper())
    assert B(l)<z.lower() and z.upper()<B(r)
    assert sn(p(z.lower()))*sn(p(z.upper()))==-1,(p,z,p(z.lower()),p(z.upper()))
    nz(p.derivative()(z))
    return z
eta=B(lo).union(B(hi))
q=quartic(eta)
b=lift(q[1],cen.b,"1e-69",*bt)
z=shadow(eta,b,q)
y=lift(z.t,yc,"1e-55",*yt)
reg,delta,piv=contact(z,y)
small(reg)
s=delta/piv
assert B("-.75541")<s<B("-.75538")
assert B("2.638")<z.g(y)<B("2.640")
print("Regular separated seventh: strict opposite endpoints of the deflated original scalar contact along common simple old-clock and mixed-mark root tubes.")
m,F,W,H4,E=[getattr(z,k) for k in ("m","F","W","H4","E")]
lam=1+Y*(s/eta)
Es=lam*E-m*((s/eta)*E[6])
for a in divmon(W*H4*Es-lam,m)[1]:small(a)
x6,x7=eta*t6,eta*y
th=nz(-m(x6)/nz(Es(x6)))
assert B("5.40e-11")<th<B("5.41e-11")
L=m+th*Es
for x in (x6,x7):
    small(L(x));nz(L.derivative()(x))
bt1=[("-.40790","-.40780"),("-.16620","-.16610"),
     (".46460",".46470"),(".72067",".72077"),(".91174",".91185")]
ff=[root(L,l,r,Q("1e-34"))for l,r in bt1]
poles=[root(m,l,r,Q("1e-37"))for l,r in
       [("-2.651","-2.650"),("-.3513","-.3511"),("-.3113","-.3110"),
        ("-.1266","-.1263"),(".46460",".46470"),(".72067",".72077"),(".91174",".91185")]]
for u in poles:nz(W(u))
nz(m(b));nz(F.derivative()(b))
yy=[*ys,y];gg=[*gs,nz(z.g(y))]
xx=[eta*t for t in yy]
X=[*xx,I,b,*ff]
assert len(X)==14
for i,x in enumerate(X):
    nz(lam(x))
    for t in X[:i]:assert abs(x-t)>B(".008"),(x,t)
    if i not in (0,7,8):nz(m(x))
Om=hull(X)
Int=[nz(mom(hull([x for i,x in enumerate(X)if i!=j])))for j in range(14)]
weights=[a/nz(Om.derivative()(x))for a,x in zip(Int,X)]
for i,x in enumerate(X):
    if i not in (0,7,8):small(Int[i]*m(x)-th*lam(x))
for j in range(14):small(dot(weights,[x**j for x in X])-I/(j+1))
defect=nz(dot(weights,[x**14 for x in X])-I/15)
small(defect-wm(F*Y**4))
print("All fourteen signed scalar moments and eleven cofactor contacts on fourteen distinct sites, strict next scalar defect and live affine factors.")
P=[ap(p)for p in v["ps"]]
row=lambda A,b:list(arb_mat(A).solve(arb_mat([[x]for x in b])))
tail=[y**(j+1)/(j+1)+gg[-1]*p(y)for j,p in enumerate(P)]
M=[[t**j for t in ys]for j in range(6)]
nz(arb_mat(M).det())
A=[[wb(a)for a in k]for k in v["A"][:6]]+[row(M,tail)+[Z]]
la=lambda t:nz(1+s*t)
nout=[la(yy[i])*(dot(A[i],[t**6 for t in yy[:i+1]])-yy[i]**7/7)/nz(gg[i])
      for i in range(1,7)]
P6=arb_poly.interpolate(yy[1:],nout)
raw=[[eta*weights[i]*a/nz(weights[j])for j,a in enumerate(k)]+[Z]*(6-i)for i,k in enumerate(A)]
for i,k in enumerate(raw):
    assert all(a==0 for a in k[i+1:])
    for j,p in enumerate(P):
        small(dot(k,[w*t**j for w,t in zip(weights[:7],yy)])/eta-weights[i]*(yy[i]**(j+1)/(j+1)+gg[i]*p(yy[i])))
    small(dot(k,[w*t**6 for w,t in zip(weights[:7],yy)])/eta-weights[i]*(yy[i]**7/7+gg[i]*P6(yy[i])/la(yy[i])))
    for j,p in enumerate((H,S,Q2)):
        val=p(yy[i]) if j<2 else p(yy[i])-s*q4*L5(yy[i])/la(yy[i])
        small(dot(k,[w*g*t**j for w,g,t in zip(weights[:7],gg,yy)])/eta-weights[i]*gg[i]*val)
assert raw[-1][-1]==0
print("All 49 scalar and 21 marked comparisons on the actual seven raw reverse rows; sixth remains separated and seventh self is exactly zero.")
assert B("1.562e-6")<defect<B("1.563e-6")
assert all(abs(w)>B("3e-13")for w in weights)
o=U["o"]
def oldroot(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return root(p,"1.3660","1.3661",Q(1,10**n))
old=FunctionType(o["old_guard"].__code__,{**o["old_guard"].__globals__,"root":oldroot})
sc=I-b;anc=ff[0];aa=(I-anc)/nz(sc)
assert B("1.7532")<aa<B("1.7534")
assert B("1.3660")<old(aa,sc,[*xx[1:],*ff[1:]])<B("1.3661")
print("Old model 72 component and 200 rooted comparisons, rank and all eligible restore divisors pass at the same geometry.")
print("No eighth, completed forward restore, high old transfer or ordinary order claim.")
