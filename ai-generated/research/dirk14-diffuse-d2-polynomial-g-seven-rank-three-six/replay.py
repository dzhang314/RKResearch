#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import ctx
R=Path(__file__).resolve().parents[1]
P0=R/"dirk14-diffuse-d2-polynomial-g-seven-rank-three-five"
m=P0/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="7d227b483f20efad725a57469dca9a9e44d4bc473555fc86288ce7566f12ef24"
for l in m.read_text().splitlines():
    h,n=l.split(maxsplit=1);assert sha256((P0/n).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as out:
    U=runpy.run_path(str(P0/"replay.py"))
assert out.getvalue()==(P0/"expected.txt").read_text()
B,I,Z,Y,nz,hull,root,dot,fit,basis=(U[n]for n in ("B","I","Z","Y","nz","hull","root","dot","fit","basis"))
ctx.dps=225
def near(x):assert 0 in x and abs(x)<B("1e-30"),x
M,E,G=(U[n]for n in ("M","E","G"))
x6=root(U["h"],".04007",".04010",F("1e-113"))
theta=nz(-M(x6)/nz(E(x6)))
assert B("-3.66e-12")<theta<B("-3.63e-12")
tail=M+theta*E
near(tail(x6));nz(tail.derivative()(x6))
bounds=[("-.112","-.110"),(".2828",".2836"),(".7030",".7041"),(".8537",".8546"),(".9502",".9510")]
ff=[root(tail,l,r,F("1e-90"),True)for l,r in bounds]
ys=[*U["ys"],x6];anchor=U["anchor"];b=B("1/2")
xx=[*ys,I,b,anchor,*ff]
assert len(xx)==14
for i,v in enumerate(xx):
    for other in xx[:i]:assert abs(v-other)>B(".003")
L=hull(xx)
II=[nz(hull([x for j,x in enumerate(xx)if i!=j]).integral()(1))for i in range(14)]
ww=[v/nz(L.derivative()(u))for u,v in zip(xx,II)]
for w in ww:nz(w)
for i,u in enumerate(xx):
    if i not in [0,6,7]:near(II[i]*M(u)-theta)
for j in range(16):near(sum((w*x**j for w,x in zip(ww,xx)),Z)-I/(j+1))
r16=sum((w*x**16 for w,x in zip(ww,xx)),Z)-I/17
assert r16>0;near(r16-B(U["Jnorm"]))
print("The true sixth clock fixes a new signed amplitude, all fourteen actual scalar sites/weights and all eleven cofactor contacts are live, with exact through-degree-fifteen scalar replay.")
P=U["P"].copy();A=[a[:]for a in U["A0"]]
gh=[G(x)for x in ys]
for g,x in zip(gh,ys):near(g-x/150)
P[5]=fit(ys[1:5],[(dot(a,[z**5 for z in ys[:i+1]])-ys[i]**6/6)/nz(gh[i])for i,a in enumerate(A)if i])
def dest(j,z):return z**(j+1)/(j+1)+G(z)*P[j](z)
ts=[dest(j,x6)for j in range(6)]
A.append([dot([p[j]for j in range(6)],ts)for p in basis(ys)])
w=ww[:6]
raw=[[w[i]*a/w[j]for j,a in enumerate(r)]+[Z]*(5-i)for i,r in enumerate(A)]
assert all(a==0 for i,r in enumerate(raw)for a in r[i+1:])
act=lambda f:[dot(a,f)for a in raw]
def eq(v,u):
    assert len(v)==len(u)
    for p,q in zip(v,u):near(p-q)
for j in range(6):eq(act([b*x**j for b,x in zip(w,ys)]),[b*dest(j,x)for b,x in zip(w,ys)])
for j in range(4):
    eq(act([b*g*u**j for b,g,u in zip(w,gh,ys)]),
       [b*g*(u**(j+1)/(j+2)+P[j+1](u)/150)for b,g,u in zip(w,gh,ys)])
print("All 36 literal scalar compares and the four original grade-action vector families on six true signed reverse rows; the vanished g pivot is paid by exact scalar equality.")
a,s=B("9/5"),B("1/2")
V=(Y*(Y-1)*(Y-a))**2
near(V(a));near(V.derivative()(a))
for x in [*ys[1:],*ff]:nz(V.derivative()((1-x)/s))
print("Unchanged original 72/200 old bank; new actual first null and ten eligible second-forward divisors live.")
print("No seventh, actual forward restore or ordinary order-fourteen claim.")
