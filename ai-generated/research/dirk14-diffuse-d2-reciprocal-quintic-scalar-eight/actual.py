#!/usr/bin/env python3
"""Origin-jet scalar attachment and actual distinct eighth, outward real replay."""
from fractions import Fraction as F
from hashlib import sha256
from math import comb, prod
from pathlib import Path
from types import FunctionType
import runpy
from flint import arb, arb_poly, ctx
ctx.dps=210
B=lambda x:arb(str(x))
Z,I=B(0),B(1)
Y=arb_poly([0,1])
def sn(a):
    if a>0:return 1
    if a<0:return -1
    raise AssertionError(("not strict",a))
def nz(a):sn(a);return a
def near(a):assert 0 in a and abs(a)<B("1e-33"),a
def box(a,b):return arb(str((a+b)/2),str((b-a)/2))
def hull(ys):return prod((Y-t for t in ys),start=Y**0)
def dot(a,b):
    assert len(a)==len(b)
    return sum((x*y for x,y in zip(a,b)),Z)
def fit(xs,ys):
    assert len(xs)==len(ys)
    p=Y*0
    for i,x in enumerate(xs):
        po=hull([t for j,t in enumerate(xs)if j!=i])
        p+=po*(ys[i]/nz(po(x)))
    return p
def solve(xs,vs):
    assert len(xs)==len(vs)
    return [dot([w[k]for k in range(len(xs))],vs)
            for w in (fit(xs,[B(int(i==j))for j in range(len(xs))])
                      for i in range(len(xs)))]
def tight(fn,lo,hi,bnd,uniform=False):
    lo,hi=F(lo),F(hi)
    sg=sn(fn(B(lo)));assert sn(fn(B(hi)))==-sg
    while hi-lo>bnd:
        m=(lo+hi)/2
        v=fn(B(m))
        if 0 in v:
            assert uniform and hi-lo<F("1e-57")
            break
        if sn(v)==sg:lo=m
        else:hi=m
    return box(lo,hi)
J4=arb_poly(list(map(B,("14/143","-112/143","28/13","-32/13","1"))))
J5=arb_poly(list(map(B,("-6/143","6/13","-24/13","24/7","-3","1"))))
bands=[(".19",".20"),(".39",".40"),(".60",".61"),(".79",".80"),(".93",".94")]
aL,aR=F(".0748"),F(".075")
at=box(aL,aR)
for l,r in bands:
    l,r=B(l),B(r)
    assert sn(J5(l)+at*J4(l))*sn(J5(r)+at*J4(r))==-1
def sc_nodes(a,prec=95):
    fn=lambda x:J5(x)+a*J4(x)
    ss=[tight(fn,l,r,F(1,10**prec),True)for l,r in bands]
    for x in ss:nz(J5.derivative()(x)+a*J4.derivative()(x))
    return ss
j6=list(map(F,("4/429","-24/143","150/143","-40/13","60/13","-24/7","1")))
mo=[sum(j6[j]*comb(j,k)for j in range(k,7))*F((-1)**k,k+1)for k in range(7)]
def oldf(p,q):
    s=nz(1-q); a=(1-p)/s
    l=(7*a*a-7*a+2)/210
    la=a**5*(2*a*a-7*a+7)/210
    return sum((B(c)*(la-l*a**(k+1))*s**k for k,c in enumerate(mo)),Z)
def res(a):
    ss=sc_nodes(a)
    return oldf(ss[2],ss[3])
sl,sr=sn(res(B(aL))),sn(res(B(aR)))
assert (sl,sr)==(-1,1)
aa=tight(res,str(aL),str(aR),F("1e-78"))
ss=sc_nodes(aa,75)
near(oldf(ss[2],ss[3]))
Xstar,Xb=ss[2:4]
s=1-Xb; a=(1-Xstar)/s
assert B("1.938")<a<B("1.942") and B(".203")<s<B(".205")
print("Exhaustive fixed real Jacobi root brackets; original guarded old orientation has strict IVT crossing.")
m0=I/8008-aa/2002
m1=I/126126-aa/24024
m2=I/2522520-aa/360360
eta=nz(m2/m1); ell=m1*m1/nz(m1*m1-m0*m2)
assert B(".039")<eta<B(".0394") and B("3.46")<ell<B("3.50")
theta=nz(m1/ell);lam=nz(1-ell)
p=F(4)
head=list(map(B,("4","2","-4/3","-5","-3")))
F5=hull(head)
t=ell*F5[1]/nz(ell*F5[2]-F5[0])
ys=[Z,*head,t,I]
Phi=hull(ys[1:7]);q0=arb_poly([Phi[0],nz(Phi[1])])
near(Phi[0]-ell*Phi[2])
M=arb_poly([Phi[j+1]-ell*Phi[j+3]for j in range(6)])
f1=Y**3*M-(Y**2-ell)*Phi-ell*q0
for r in f1.coeffs():near(r)
for yy in ys[1:7]:nz(M(yy))
for yy in ys:nz(q0(yy))
nz(Phi(I))
XX=[eta*y for y in ys]
allx=[*XX,*ss,I]
assert len(allx)==14
for i,x in enumerate(allx):
    for t in allx[:i]:assert abs(x-t)>B(".020")
L=hull(allx)
Is=[hull([y for j,y in enumerate(allx)if i!=j]).integral()(1)for i in range(14)]
ws=[nz(ia)/nz(L.derivative()(x))for ia,x in zip(Is,allx)]
for b in ws:nz(b)
for j in range(14):near(sum((w*x**j for w,x in zip(ws,allx)),Z)-I/(j+1))
r15=dot(ws,[x**14 for x in allx])-I/15
nz(r15);near(r15+L.integral()(1))
for yy,xx,Ia in zip(ys[1:],XX[1:],Is[1:]):
    near(Ia*yy**3-theta*eta**5*ell*q0(yy))
print("Fourteen signed live scalar sites, all scalar moments through degree thirteen, and strict size-fifteen scalar defect.")
cc=lambda yy:yy**4/(ell*q0(yy))
cp=[cc(y)for y in ys]
pc={0:Y*0,1:Y*0,2:q0*(ell/(6*B(p)))}
A=[[Z],[B(p)/2,B(p)/2]]
def tgt(j,x):return x**(j+1)/(j+1)+cc(x)*pc[j](x)
def row(i):
    x=ys[i];A.append(solve(ys[:i+1],[tgt(j,x)for j in range(i+1)]))
def defects(j):
    return [(dot(a,[v**j for v in ys[:i+1]])-ys[i]**(j+1)/(j+1))/cp[i]
            for i,a in enumerate(A)if i]
row(2)
pc[3]=q0*fit(ys[1:3],[d/nz(q0(y))for d,y in zip(defects(3),ys[1:3])])
row(3)
for j in range(4,7):
    pc[j]=fit(ys[1:j],defects(j))
    if j!=6:row(j)
y0=-q0[0]/nz(q0[1]);near(pc[4](y0))
row(6)
gamma=I/2
A.append(solve(ys[:7],[tgt(j,I)-gamma for j in range(7)])+[gamma])
wb=ws[:8]
raw=[[eta*wb[i]*a/wb[j]for j,a in enumerate(row)]+[Z]*(7-i)for i,row in enumerate(A)]
assert all(a==0 for i,row in enumerate(raw)for a in row[i+1:])
act=lambda f:[dot(row,f)/eta for row in raw]
def arr(q):return [b*c*q(yy)for b,c,yy in zip(wb,cp,ys)]
def fmt(q,k):
    g=act(arr(q))
    near(g[0]);d=[v/(w*c)for v,w,c in zip(g[1:],wb[1:],cp[1:])]
    P=fit(ys[1:],d)
    for j in range(k+1,7):near(P[j])
    return P
for j in range(7):
    for aa,bb in zip(act([w*y**j for w,y in zip(wb,ys)]),[w*tgt(j,y)for w,y in zip(wb,ys)]): near(aa-bb)
G=pc[2];H=fmt(G,2)-B(p)/2*G
near(H(y0));near(pc[3](y0))
for q in [G,Y*G,H,pc[3]]:fmt(q,3)
for q in [Y**j for j in range(4)]:fmt(q,4)
S=fmt(Y*G,3);nz(S(y0))
P=fit(ys[:7],cp[:7])
nz(cp[7]-P(I))
print("Actual eight with 56 original scalar comparisons, 4 grade-ten and 4 full grade-nine inputs; live fourth grade-nine direction and physical eighth input pivot.")

R=Path(__file__).resolve().parents[1]
pins={
    "dirk14-null-restore-fourth-delay-eight":"68b41efd622862bbfca81638c0df6e04702331336d33ffb9eba29e70a5663cb2",
    "dirk14-null-restore-fourth-delay":"ebc3fe9d21bed22eb4171212e8adba1f05ac2d73db0ea42e5097b1ac36f0cd8b",
    "dirk14-nine-old-latest-clean-restore":"aa7b8f666b9e1f9e8dedbb52aab77e2d35c5a66c94800c335c5238a91e6eaf3e",
}
for d,h in pins.items():
    p0=R/d;m=p0/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==h
    for l in m.read_text().splitlines():
        h,n=l.split(maxsplit=1);assert sha256((p0/n).read_bytes()).hexdigest()==h
o=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
near(o["old_poly"](a)(s))
def newz(ff,lo,hi,d):
    assert (lo,hi)==("1.54","1.555")
    return o["root"](ff,"1.447","1.450",d)
og=o["old_guard"]
og=FunctionType(og.__code__,{**og.__globals__,"root":newz})
unused=[ss[i]for i in (0,1,4)]
z=og(a,s,unused)
assert B("1.447")<z<B("1.450")
k=(Y*(Y-1)*(Y-a))**2
near(k(a));near(k.derivative()(a))
for t in unused:nz(k.derivative()((1-t)/s))
print("Original moving old 72 reads, 200 profiles, rank and copy guards passed, with first-forward null and three live unused second-forward divisors.")
print("No ninth, complete forward restore, or full rooted order asserted.")
