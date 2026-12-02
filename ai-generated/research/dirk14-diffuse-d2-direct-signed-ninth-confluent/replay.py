#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import arb_poly,arb_mat,ctx

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-oriented-nine-targets"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="4d51be54515f2e584663e1339e237d5112c407de5acc292c9df687ed1f2c9ca1"
for line in M.read_text().splitlines():
    h0,f=line.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as check:
    d0=runpy.run_path(str(D/"replay.py"))
assert check.getvalue()==(D/"expected.txt").read_text()
for n in ("a","b","A6","g","g6","tau","gt","s","eta","y","X","I","B","U","Ys","GG","Xall",
          "ysall","w","lam","rv","pv","jr","Qv","T6","solve","dot","nz","gal","h","quotient0"):
    globals()[n]=d0["S"][n] if n=="g6" else d0[n]
S=d0["S"]
T,om,H7,K,Ii,P,H,L5,Q2,n0=(S[t] for t in ("T","om","H7","K","Ii","P","H","L5","Q2","S"))
ctx.dps=355
def evcheck(a,b=0):
    c=a-b
    assert 0 in c and abs(c)<B("1e-3"),c

xl=Xall[4]
Y=arb_poly([0,1])
L=1+s*Y
Qpol=[L*H,L*n0,L*Q2-s*U["q4"]*L5]
def ytox(p):
    return arb_poly([c/eta**j for j,c in enumerate(p.coeffs())])
def split(p,x):
    q,r=U["divmon"](p,X-x)
    for c in r:evcheck(c)
    return q
intdiff=arb_poly([sum(om[m]/(m-j) for m in range(j+1,om.degree()+1)) for j in range(om.degree())])
assert intdiff.degree()==13
for j,x in enumerate(Xall):evcheck(intdiff(x),Ii[j])
nz(intdiff(xl))
evcheck(K*xl*lam(xl/eta)/intdiff(xl),GG[4])
print("Polynomial divided integral agrees on all 14 scalar sites, including the live earlier fifth.")

F=(X-1)*(X-b)*(X-a)
R,rr=U["divmon"](K*T,(X-a)*(X-b))
for c in rr:evcheck(c)
assert R.degree()==3
V=[F.derivative(),X*F.derivative(),F]
rem=[U["divmon"](v,R)[1] for v in V]
MV=[[p[j] if j<len(p) else B(0) for p in rem]for j in range(3)]
nz(arb_mat(MV).det())
def cardinal(x):
    q=split(R,x)*(1/nz(R.derivative()(x)))
    t=solve(MV,[q[j]for j in range(3)])
    return F(Xall[7])*dot(t,[v(Xall[7])for v in V])/nz(F(x))

rnum=[split(K*X*ytox(L*Y**j)-intdiff*ytox(rv[j]),xl)for j in range(3)]
anum=[split(K*X*ytox(qp-L*p)-intdiff*ytox(r),xl) for qp,p,r in zip(Qpol,pv,jr)]
iv=[*GG[:8]]
ff=[h,[u*t**3 for u,t in zip(GG,ysall)]]
ff0=[d0["p0"],quotient0(ff[1])]
fh=[arb_poly.interpolate(Ys[:6],f[:6]) for f in ff]
fhj=[r.integral()for r in fh]
fp=[sum((r[j]*p for j,p in enumerate(P)),arb_poly())for r in fh]
fdel=[split(K*X*ytox(f0)-intdiff*ytox(r),xl) for f0,r in zip((arb_poly([1]),L*Y**3),fh)]
fint=[split(intdiff*ytox(j)+K*X*ytox(L*p-t),xl)for j,p,t in zip(fhj,fp,ff0)]
Hbar=split(H7,xl)
for qq,ix in enumerate((11,12,13)):
    x,t,z=Xall[ix],ysall[ix],GG[ix]
    gap=nz(x-xl)
    ivx=nz(intdiff(x))
    E=cardinal(x)
    evcheck(intdiff(x),Ii[ix])
    evcheck(om.derivative()(x)/(ivx*gap),-K*x*(1-x)*Hbar(x)*T.derivative()(x)/ivx)
    for j in range(3):
        evcheck(rnum[j](x)*gap/ivx,z*t**j-rv[j](t))
        evcheck(anum[j](x)*gap/ivx,z*(Qv(t)[j]-pv[j](t))-jr[j](t))
    cols=[[gt*tau**j-rv[j](tau),g*y**j-rv[j](y),rnum[j](x)/ivx]for j in range(3)]
    nz(arb_mat(cols).det())
    pp=solve(cols,[p(x)/ivx for p in anum])
    for j,row in enumerate(cols):
        evcheck(dot(row,pp)*gap,z*(Qv(t)[j]-pv[j](t))-jr[j](t))
    # Independent compact allocation check uses the existing actual slice.
    evcheck(-E*w[7]*(d0["actual8"][1]-h[7]*d0["p0"](y)),w[ix]*(gal[1][ix]-h[ix]*d0["p0"](t)))
    if qq:
        continue
    for j,(f,pi,r,jr0,Dn,Fn) in enumerate(zip(ff,ff0,fh,fhj,fdel,fint)):
        dl=w[7]*(dot(A6[7],f[:8])-h[7]*pi(y))
        low=dot(pp[:2],[f[q]-r(Ys[q]) for q in (6,7)])
        norm=low+pp[2]*Dn(x)/ivx+Fn(x)/ivx+dl*E*om.derivative()(x)/(ivx*gap)
        actual=d0["errs"][0][0] if j==0 else s*d0["errs"][0][1]-s**(-3)*d0["errs"][0][0]
        evcheck(norm,actual/gap)
        lo,hi=("-9.81","-9.78") if j==0 else ("-2.74","-2.72")
        assert B(lo)<norm<B(hi),norm
print("Three live divided marked pivots and compact single-receiver target weights on the exact separated reference.")
print("Both normalized high debts match independently at the first receiver and are strictly nonzero.")
print("No promotion at collisions, new ninth, or ordinary order claim.")
