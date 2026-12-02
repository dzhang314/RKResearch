#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy
from flint import arb,arb_mat,arb_poly,ctx

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-quadratic-one-high-ninth"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="6dce673d30498914857a3271782f39681090d7100ef69323f516f9ade2d97fb0"
for l in M.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as cap:
    S=runpy.run_path(str(D/"replay.py"))
assert cap.getvalue()==(D/"expected.txt").read_text()
for n in ("B","I","Z","D","ev","exact","eq","nz","quad","pe","pm","pp","psub","pd","hull","dot","row","fit",
          "der","int0","solve","root","jacs","J6","jack","W"):
    globals()[n]=S[n]
ctx.dps=375
# The same checked jet arithmetic, with dimension eight for this separate map.
D.__init__.__globals__["n"]=8
def sixth(c,b,a,lo,hi):
    assert (lo,hi)==("2.768","2.770")
    return quad(c,b,a,"2.25","2.4")
def eighth(c,b,a,lo,hi):
    assert (lo,hi)==(".0973",".0975")
    return quad(c,b,a,".0360",".0363")
low0=S["A"]["low"]
low=FunctionType(low0.__code__,{**low0.__globals__,"quad":sixth})
sc0=S["scaled"]
scale=FunctionType(sc0.__code__,{**sc0.__globals__,"low":low})
q0=S["fn"]
gap=exact(".010")
def fn(t6,y,eta,a,b,x,d7,tau,full=False):
    q=FunctionType(q0.__code__,{**q0.__globals__,"d7":d7,"tau":tau,"scaled":scale,"quad":eighth})
    f,o=q(t6,y,eta,a,b,x,full=True)
    vals=[*f[:5],x-o["pph"][4]-gap,o["defects"][0],f[-1]/50]
    return (vals,o)if full else vals
d7=exact("-.06");tau=exact("2.2899355155615")
cs=[
"10.392381904042269417457626586695097561939451903924119",
".41972632509888544555242566261090540824211965803055642",
".205121818291263023470991207450958055845610846232174381",
".185815671489852363506741931715448683377752994774328143",
".562437948747654178914107463190133720495794238998584062",
".283495757721684031294654943267944074460814461642712042",
]
def jac(vv):
    z=[D(v,[I if i==j else Z for i in range(8)])for j,v in enumerate(vv)]
    return arb_mat([v.d for v in fn(*z)])
def j6(vv):
    jf=jac([*vv,d7,tau])
    return arb_mat([[jf[i,j]for j in range(6)]for i in range(6)])
cen=[B(x).mid()for x in cs]
for _ in range(5):
    rr=j6(cen).inv()*arb_mat([[f]for f in fn(*cen,d7,tau)[:6]])
    assert all(abs(q)<B("1e-6")for q in rr)
    cen=[(a-b).mid()for a,b in zip(cen,rr)]
rad=B("1e-45");box=[x+arb(0,rad.upper())for x in cen]
P0=j6(cen).inv();P=arb_mat([[P0[i,j].mid()for j in range(6)]for i in range(6)])
assert all(P[i,j].is_exact()for i in range(6)for j in range(6))
nz(P.det())
E=arb_mat([[I if i==j else Z for j in range(6)]for i in range(6)])-P*j6(box)
k=B("1e-5")
assert all(sum(abs(E[i,j])for j in range(6))<k for i in range(6))
dx=P*arb_mat([[v]for v in fn(*cen,d7,tau)[:6]])
assert max(abs(q)for q in dx)+k*rad<rad
t6,y,eta,a,b,x=box
fs,o=fn(*box,d7,tau,full=True)
for z in (*fs[:6],*o["rem"],*o["rr"],o["sur"],o["first"]):eq(z)
s,q=o["s"],o["q"];lam=o["lam"]
nz(s*(s*s-2*q));nz(o["h8"]);nz(o["det"]);nz(o["alloc"])
assert B(".0006731")<fs[-2]<B(".0006733") and B("-.0007068")<fs[-1]<B("-.0007065")
J=jac([*box,d7,tau])
U=arb_mat([[J[i,j]for j in (6,7)]for i in range(6)])
V=arb_mat([[J[i,j]for j in range(6)]for i in (6,7)])
W0=arb_mat([[J[i,j]for j in (6,7)]for i in (6,7)])
SCH=W0-V*j6(box).inv()*U
assert B("1.20e-5")<SCH.det()<B("1.22e-5")
print("Six-coordinate exact fixed-gap root; two-dimensional true high map has strictly live Schur determinant.")
T=arb_poly(o["T"]);X=arb_poly([0,1])
ft=[root(T,*p,Q("1e-29"))for p in ((".7702",".7706"),(".9267",".9271"))]
xall=[*o["pph"],I,b,a,x,*ft]
assert len(xall)==14
for i,t in enumerate(xall):
    nz(lam(t/eta))
    for z in xall[:i]:assert abs(z-t)>B(".0099")
om=arb_poly(hull(xall))
for t in (om-arb_poly(o["phys"])).coeffs():eq(t)
Iv=[nz(pe(int0(hull(xall[:i]+xall[i+1:])),I))for i in range(14)]
w=[u/nz(om.derivative()(t))for u,t in zip(Iv,xall)]
assert all(abs(t)>B("3e-11")for t in w)
g=[Z if i in (0,8,9)else nz(o["K"]*t*lam(t/eta)/u)for i,(t,u) in enumerate(zip(xall,Iv))]
for i,t in enumerate(o["gall"]):eq(g[i]-t)
eq(g[11]-o["g9"])
for i in (*range(1,8),*range(10,14)):eq(Iv[i]*g[i]-o["K"]*xall[i]*lam(xall[i]/eta))
for j in range(14):eq(dot(w,[t**j for t in xall])-I/(j+1))
err=nz(dot(w,[t**14 for t in xall])-I/15)
assert B("-1.461e-8")<err<B("-1.459e-8")
print("Actual fourteen scalar moments and eleven quadratic cofactor identities on all fourteen separated live masses; strict next scalar failure.")

idx=[*range(8),11]
ys=[xall[i]/eta for i in idx];gs=[g[i]for i in idx];ws=[w[i]for i in idx]
A0=o["rows"];F6=o["F6"];r6=psub([0,0,0,0,0,0,1],F6)[:6]
for i,(rk,t,g0) in enumerate(zip(A0,ys,gs)):
    rw=[eta*ws[i]*a/nz(ws[j])for j,a in enumerate(rk)]+[Z]*(len(A0)-len(rk))
    assert len(rw)==9 and all(z==0 for z in rw[i+1:])
    sc=lambda f:dot(rw,[w*f(y,h)for w,y,h in zip(ws,ys,gs)])/(eta*ws[i])
    for j,t0 in enumerate(o["sva"](t,g0)):eq(sc(lambda t,g:t**j)-t0)
    z=pe(int0(r6),t)+g0*dot(r6,o["rat"](t))
    z+=sum(rk[j]*pe(F6,ys[j])for j in range(6,len(rk)))
    eq(sc(lambda y,g:y**6)-z)
    for j,t0 in enumerate(o["mark"](t)):eq(sc(lambda y,g:g*y**j)-g0*t0)
eq(A0[6][6]-d7);nz(A0[6][6])
print("All 63 scalar and 27 marked raw comparisons through the literal ninth, with original signed chronology.")

U0=[arb_poly(der(o["F"])),arb_poly([0]+der(o["F"])),arb_poly(o["F"])]
qids=(11,12,13)
M=[[d(xall[i])for i in qids]for d in U0]
tt=[t/eta for t in xall];hh=[y/nz(lam(t))for t,y in zip(tt,g)]
fd=[hh,[h*t**4 for h,t in zip(hh,tt)]]
deps=[]
for j,f in enumerate(fd):
    b0=fit([dot(A0[i],f[:i+1])/nz(hh[i])for i in range(1,7)],tt[1:7])
    q0=[h*pe(b0,t)for h,t in zip(hh,tt)]
    re=dot(A0[7],f[:8]);del8=w[7]*(re-q0[7])
    cf=solve(M,[-del8*d(xall[7])for d in U0])
    q0[7]=re
    for i,v in zip(qids,cf):q0[i]+=v/nz(w[i])
    for d in U0:eq(sum(w[i]*d(xall[i])*q0[i]for i in (*range(8),*qids)))
    dh=dot(A0[8],[f[i]for i in idx])-q0[11]
    eq(dh-o["defects"][j]);deps.append(dh)
eq(2*(s*deps[1]-deps[0]/s**3)-fs[-1])
eq(deps[0]-fs[-2])
print("Independent actual projection targets verify the two strictly unclosed ninth high outputs.")

J5=arb_poly(jacs[5]);J6p=arb_poly(J6);J7=arb_poly(list(map(exact,jack(7))))
ma=arb_mat([[J5(t),J6p(t)]for t in (a,b)])
nz(ma.det());nz(J6p(b))
c5,c6=ma.solve(arb_mat([[-J7(t)]for t in (a,b)]))
pr,r=W["divmon"](J7+c6*J6p+c5*J5,(X-a)*(X-b))
for t in r:eq(t)
eq(((X*pr).integral()*arb_poly(o["F"])).integral()(I))
def oldroot(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return root(p,"1.410","1.425",Q("1e-22"))
old0=W["o"]["old_guard"]
old=FunctionType(old0.__code__,{**old0.__globals__,"root":oldroot})
sc=nz(I-b)
assert B("1.410")<old((I-a)/sc,sc,[*xall[1:8],*xall[11:]])<B("1.425")
print("True oriented old paired primitive, original 72 and 200 old comparisons and physical restore divisors.")
print("This certifies local two-control independence at fixed physical separation, not a simultaneous high zero or an order bound.")
