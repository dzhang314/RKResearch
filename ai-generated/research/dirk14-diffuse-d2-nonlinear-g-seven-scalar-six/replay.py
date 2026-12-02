#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
import sympy as S
from flint import arb_poly,ctx
R=Path(__file__).resolve().parents[1]
D=R/"dirk14-diffuse-d2-nonlinear-g-seven-scalar-five"
p=D/"SHA256SUMS"
assert sha256(p.read_bytes()).hexdigest()=="8cf42f2840f2df83f6263f2a0fdaf395cdebe978c301814086737658b23eafdf"
for l in p.read_text().splitlines():
    h,f=l.split(maxsplit=1);assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as a:
    U=runpy.run_path(str(D/"replay.py"))
assert a.getvalue()==(D/"expected.txt").read_text()
ctx.dps=225
B,I,Z,Y,nz,hull,root=(U[v]for v in ("B","I","Z","Y","nz","hull","root"))
old=U["U"];h,Dold,M,e=(U[v]for v in ("h","b","M","e"))
xa=U["xa"];a,s=B("19/10"),1-Dold
ys=U["ys"][:]
def near(x):assert 0 in x and abs(x)<B("1e-24"),x
g=Y*arb_poly([M[k]*h**k for k in range(7)])*(I/(6*nz(M(h))))
PP=[arb_poly([U["h0"](x)for x in old["pS"][j]])for j in range(5)]
def pof(v):
    p=S.Poly(v,old["t"])
    return arb_poly([U["h0"](old["n"](p.nth(j)))for j in range(p.degree()+1)])
H,S0=pof(old["HH"]),pof(old["S0"])
T=[Y**(j+1)*(I/(j+1))+g*PP[j]for j in range(5)]
F5=hull(ys)
def div(p,q):
    n,m=p.degree(),q.degree()
    assert n>=m and q[m]==I
    st=[p[j]for j in range(n+1)];d=[Z]*(n-m+1)
    for k in range(n-m,-1,-1):
        d[k]=st[k+m]
        for j in range(m):st[k+j]-=d[k]*q[j]
    return arb_poly(d),arb_poly(st[:m])
q0,r0=div(g,F5)
q1,r1=div(Y*g,F5)
def lf(p):return sum([T[j]*p[j]for j in range(5)],Y*0)
A0=g*H-lf(r0)
A1=g*S0-lf(r1)
K=q0*A1-q1*A0
P,R0=div(K,F5)
for v in R0.coeffs():near(v)
t=root(P,"1.3939","1.3942",F("1e-63"))
near(K(t))
assert B("1.39402")<t<B("1.39404") and B("-2.11")<q0(t)<B("-2.08")
zt=A0(t)/q0(t)-lf(F5)(t)
p5=(zt-t**6/6)/nz(g(t))
x6=h*t
assert B(".58760")<x6<B(".58762")
theta=nz(-M(x6)/nz(e(x6)))
assert B("-4.76e-15")<theta<B("-4.73e-15")
tail=M+theta*e;near(tail(x6));nz(tail.derivative()(x6))
xs=[root(tail,l,r,F("1e-42"))for l,r in
    [(".06426",".06431"),(".20467",".20474"),(".60644",".60653"),
     (".79504",".79513"),(".93564",".93573")]]
ys.append(t)
xx=[*[h*x for x in ys],I,Dold,xa,*xs]
assert len(xx)==14
for i,v in enumerate(xx):
    for u in xx[:i]:assert abs(v-u)>B(".018")
L=hull(xx)
ii=[nz(hull([v for j,v in enumerate(xx)if j!=i]).integral()(1))for i in range(14)]
ww=[a/nz(L.derivative()(x))for a,x in zip(ii,xx)]
for i,x in enumerate(xx):
    if i not in [0,6,7]:near(ii[i]*M(x)-theta)
for j in range(14):near(sum((w*x**j for w,x in zip(ww,xx)),Z)-I/(j+1))
df=sum((w*x**14 for w,x in zip(ww,xx)),Z)-I/15
assert df>0;near(df-U["be"]*U["norm"])
print("True separated sixth cofactor/mark root, live G leading pivot, new signed scalar amplitude with all original 14 scalar moments and strict next defect.")
def dot(a,b):
    assert len(a)==len(b)
    return sum((x*y for x,y in zip(a,b)),Z)
def basis(x):
    return [(f*(I/nz(f(v))))for i,v in enumerate(x)for f in [hull([z for j,z in enumerate(x)if j!=i])]]
def fit(x,y):
    assert len(x)==len(y)
    return sum([p*a for p,a in zip(basis(x),y)],Y*0)
A=[p[:]for p in U["A0"]]
read=[(dot(A[i],[x**5 for x in ys[:i+1]])-ys[i]**6/6)/nz(g(ys[i]))for i in range(1,5)]
PP.append(fit(ys[1:],[*read,p5]))
T.append(Y**6*(I/6)+g*PP[5])
A.append([dot([p[j]for j in range(6)],[f(t)for f in T])for p in basis(ys)])
w=ww[:6]
raw=[[h*w[i]*a/w[j]for j,a in enumerate(row)]+[Z]*(5-i)for i,row in enumerate(A)]
assert all(a==0 for i,row in enumerate(raw)for a in row[i+1:])
act=lambda v:[dot(row,v)/h for row in raw]
def same(u,v):
    assert len(u)==len(v)
    for a,b in zip(u,v):near(a-b)
for j in range(6):same(act([wi*x**j for wi,x in zip(w,ys)]),[wi*T[j](x)for wi,x in zip(w,ys)])
for k,Q in enumerate((H,S0)):
    same(act([wi*g(x)*x**k for wi,x in zip(w,ys)]),[wi*g(x)*Q(x)for wi,x in zip(w,ys)])
assert abs(g(ys[2])/ys[2]-I/6)>B(".07")
m3=act([wi*g(x)*x*x for wi,x in zip(w,ys)])
R2=fit(ys[1:],[dot(row,[g(y)*y*y for y in ys[:i+1]])/nz(g(x))for i,(x,row) in enumerate(zip(ys,A))if i])
same(m3,[wi*g(x)*R2(x)for wi,x in zip(w,ys)])
print("All 36 actual scalar comparisons, both genuine rank-three G/YG transfers and the third true grade-nine-to-eight Y²G vector passed on six original rows.")
V=(Y*(Y-1)*(Y-a))**2;near(V(a));near(V.derivative()(a))
for x in [*[h*y for y in ys[1:]],*xs]:nz(V.derivative()((1-x)/s))
print("Old canonical 72/200 unchanged, new actual restore divisors independently live.")
print("No seventh, actual forward restore, other old high tests or full ordinary order claimed.")
