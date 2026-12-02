#!/usr/bin/env python3
"""Independent guarded real head join, then all original raw component checks."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import arb,arb_mat,arb_poly,ctx
from generic import dot,ev,fit,loc,solve
R=Path(__file__).resolve().parents[1]
scalar=R/"dirk14-diffuse-d2-quintic-nonzero-shift-scalar"
man=scalar/"SHA256SUMS"
assert sha256(man.read_bytes()).hexdigest()=="bdd28e8deb1fe718493c5ccf6155385f519a8ba8676f39cf3ad67a0ce7a1b18d"
for l in man.read_text().splitlines():
    h,n=l.split(maxsplit=1);assert sha256((scalar/n).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as a:
    U=runpy.run_path(str(scalar/"replay.py"))
assert a.getvalue()==(scalar/"expected.txt").read_text()
ctx.dps=210
D,b,nz=U["D"],U["b"],U["nz"]
def near(x):assert 0 in x and abs(x)<b("1e-36"),x
I,Z=b(1),b(0)
z,eta,theta=U["z"],U["eta"],U["theta"]
cc=[
    "-0.646179432308746423883276857832876262598212253177187372449972532925753142356188",
    "4.16658986933287164185796302776205245696471599259827354901223841017386698656279",
]
B=arb_mat([list(map(b,a))for a in [
    ["163.477785211483585725762500016397150687","-1464.952866372758705670088748435780046"],
    ["-546.7682811128872680214241281277014894","3271.017598574251692663863923104981904"],
]])
nz(B.det())
rad=b("1e-49");q=[arb(x,"1e-49")for x in cc]
J=arb_mat([a.d[:2]for a in loc(D(z),D(q[0],[I,Z,Z,Z]),D(q[1],[Z,I,Z,Z]),D)[0]])
I2=arb_mat([[I,Z],[Z,I]]);E=I2-B*J
assert all(sum((abs(E[i,j])for j in range(2)),Z)<b("1e-22")for i in range(2))
F0=arb_mat([[x.x]for x in loc(D(z),D(cc[0]),D(cc[1]),D)[0]])
d=B*F0
assert all(abs(d[i,0])+rad*b("1e-22")<rad for i in range(2))
u,g=q
assert b("-.64618")<u<b("-.64617") and b("4.16658")<g<b("4.16660")
de,(t,lam,ys,Phi,M,c,P,G,H,S,A,piv,r7)=loc(z,u,g,b)
for v in de+[r7,S[5]]:near(v)
assert b("1.98")<piv[0]<b("2.00") and b("1.17")<piv[1]<b("1.20")
gg=-P[2][0]/nz(P[2][1]);assert abs(ev(S,gg))>b(".006")
nm=nz(ev(M,t)-lam*nz(ev(Phi,t)))
ct=t/nm;nz(ct);nz(lam)
assert abs(ct-ev(fit(ys,c),t))>b(".0001")
print("Outward two-variable contraction pays the two genuine early gates, with distinct original clocks, live lower pivots and independent fourth grade-nine direction.")
ys.append(t);c.append(ct)
A.append(solve(ys[:7],[t**(j+1)/(j+1)+ct*ev(P[j],t)for j in range(7)])+[Z])
assert A[-1][-1]==0
N=[eta*y for y in ys]
other=[I,U["xa"],U["xb"],*U["ff"]]
xx=[*N,*other]
assert len(xx)==14
for i,x in enumerate(xx):
    for y in xx[:i]:assert abs(x-y)>b(".020")
hull=U["hull"];full=hull(xx)
YY=arb_poly([0,1])
intp=lambda i:hull([y for j,y in enumerate(xx)if i!=j]).integral()(1)
II=[nz(intp(i))for i in range(14)]
ww=[h/nz(full.derivative()(x))for h,x in zip(II,xx)]
for v in ww:nz(v)
for i,y in enumerate(ys[1:],1):
    m=ev(M,y)-(lam*ev(Phi,y)if i==7 else Z)
    near(II[i]-theta*eta**5*m)
for j in range(14):
    near(sum((w*x**j for w,x in zip(ww,xx)),Z)-I/(j+1))
b15=sum((w*x**14 for w,x in zip(ww,xx)),Z)-I/15
nz(b15);near(b15+full.integral()(1))
print("Recomputed all fourteen signed scalar weights at the moving actual eight; all scalar moments and strict next-order scalar defect passed.")
w=ww[:8]
raw=[[eta*w[i]*a/w[j]for j,a in enumerate(row)]+[Z]*(7-i)for i,row in enumerate(A)]
assert all(r==0 for i,row in enumerate(raw)for r in row[i+1:])
Ac=lambda p:[dot(row,p)/eta for row in raw]
def arr(p):return [w0*c0*ev(p,y)for w0,c0,y in zip(w,c,ys)]
def same(a,b):
    assert len(a)==len(b)
    for p,q in zip(a,b):near(p-q)
for j in range(7):
    same(Ac([b*y**j for b,y in zip(w,ys)]),
         [b*(y**(j+1)/(j+1)+cc*ev(P[j],y))for b,cc,y in zip(w,c,ys)])
same(Ac(arr(P[2])),[h+g/2 for h,g in zip(arr(H),arr(P[2]))])
for q0,k in [(P[2],3),([Z,*P[2]],3),(H,3),(P[3],3)]+[([Z]*j+[I],4)for j in range(4)]:
    o=Ac(arr(q0))
    near(o[0])
    p=fit(ys[1:],[v/(bb*cc)for v,bb,cc in zip(o[1:],w[1:],c[1:])])
    for j in range(k+1,7):near(p[j])
same(Ac(arr([Z,*P[2]])),arr(S[:4]))
print("All 56 original raw scalar comparisons and four grade-ten plus four full grade-nine actions passed; actual eighth self is zero.")
print("Old 72/200, original rank and restore-divisor guards on the same unchanged scalar/old branch replayed through the pinned dependency.")
print("No ninth, actual future forward restores or full ordinary order-fourteen tableau is claimed.")
