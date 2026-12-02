#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy
from flint import arb, arb_mat, arb_poly, ctx

R=Path(__file__).resolve().parents[1]
def load(s,h):
    D=R/("dirk14-diffuse-d2-direct-signed-"+s)
    M=D/"SHA256SUMS"
    assert sha256(M.read_bytes()).hexdigest()==h
    for line in M.read_text().splitlines():
        h,f=line.split(maxsplit=1)
        assert sha256((D/f).read_bytes()).hexdigest()==h
    with redirect_stdout(StringIO()) as cap:
        V=runpy.run_path(str(D/"replay.py"))
    assert cap.getvalue()==(D/"expected.txt").read_text()
    return V
W=load("degree-five-old-pairs","c5517de2d4f287c9978b7163bdff8840c0bf8702c349bc5e89064fc57f1d1dae")
load("degree-five-quartic","29b7cd2ca9b57afa4fedafa6f291218d1bcff0082f1649661cd2cf843a36678b")
S0=load("quadratic-one-high-ninth","6dce673d30498914857a3271782f39681090d7100ef69323f516f9ade2d97fb0")
A=S0["A"]
for name in ("B","I","Z","D","ev","pp","pm","psub","pe","pd","hull","dot","row","fit","der","int0",
             "psum","det","root","J6","jacs","norms","nz","eq","exact"):
    globals()[name]=S0[name]
ctx.dps=375
def sixth(c,b,a,l,r):
    assert (l,r)==("2.768","2.770")
    return S0["quad"](c,b,a,"2.2017","2.2019")
L=A["L"]
t6=A["wb"](L["z6"][5])
lo0=A["low"]
low=FunctionType(lo0.__code__,{**lo0.__globals__,"quad":sixth})
sc0=S0["scaled"]
scale=FunctionType(sc0.__code__,{**sc0.__globals__,"low":low})
head=low(t6)
for i,z in enumerate(head[0]):eq(z-A["wb"](L["z6"][i]))
for i,z in enumerate(head[1]):eq(z-A["wb"](L["g0"][i]))
rho=head[5][1][5]/nz(head[5][0][5])
nz(pe(head[7],rho));nz(head[7][2])

((lo,hi),mult)=W["ints"][0]
assert mult==1
ss=W["B"](lo).union(W["B"](hi))
disc=W["P"](W["di"])(ss)
assert disc>0
a,b=(ss-disc.sqrt())/2,(ss+disc.sqrt())/2
assert B("-.04989")<a<B("-.04986") and B(".76013")<b<B(".76016")
tau=exact("5.387321481313693")

# Genuine marked compatibility, with height paid by the true Jacobi equation.
def fn(d7,y,eta,full=False):
    ys,gs,rows,F6,rj,jr,rho,g7,s,q,ll,PP,QQ,U,rem,d6,first=scale(t6,tau,d7)
    lam=lambda t:pe(ll,t)
    for t in (*ys,tau,y):nz(ev(lam(t)))
    nz(ev(eta));nz(ev(q));nz(ev(d6));nz(ev(g7))
    rat=lambda t:[pe(p,t)/lam(t)for p in PP]
    sva=lambda t,g:[t**(j+1)/(j+1)+g*p for j,p in enumerate(rat(t))]
    mar=lambda t:[pe(p,t)/lam(t)for p in QQ]
    proper=[*ys[1:],tau,y];dp=der(hull(proper))
    cv=[t*lam(t)*pe(J6,eta*t)/nz_ev(pe(dp,t))for t in proper]
    den=sum(z/nz_ev(g)for z,g in zip(cv,[*gs[1:],g7]))
    g8=-nz_ev(cv[-1])/nz_ev(den)
    d0=[g7*tau**j-pe(p,tau)for j,p in enumerate(rj)]
    d1=[g8*y**j-pe(p,y)for j,p in enumerate(rj)]
    rhs=[g8*pe(p,y)/lam(y)-pe(j,y)for p,j in zip(U,jr)]
    md=det([d0,d1,rhs])
    pph=[eta*t for t in [*ys,tau,y]]
    gall=[*gs,g7,g8]
    H7=hull(pph[1:]);DH7=der(H7)
    rhsT=[-x*lam(t)/(nz_ev(g)*nz_ev(pe(DH7,x)))for x,t,g in zip(pph[1:],proper,gall[1:])]
    z=[sum(c*pe(p,x)for c,x in zip(rhsT,pph[1:]))/u for p,u in zip(jacs,norms)]
    T=psum(pm(p,t)for p,t in zip(jacs[:6],z[:6]));K=1/nz_ev(T[5])
    res=[md*100,K*pe(T,a),K*pe(T,b)]
    if not full:return res
    de0=nz_ev(d0[1]-rho*d0[0]);de1=nz_ev(d1[1]-rho*d1[0]);gap=nz_ev(y-tau)
    E=rhs[1]-rho*rhs[0];S=rhs[2]-rho*rhs[1]
    piv=gap*de0*de1
    p8,d8=(y*E-S)/(gap*de0),(S-tau*E)/(gap*de1)
    rows.append(row([v-d7*tau**j for j,v in enumerate(sva(tau,g7))],ys)+[d7])
    rows.append(row([v-p8*tau**j-d8*y**j for j,v in enumerate(sva(y,g8))],ys)+[p8,d8])
    return res,dict(ys=[*ys,tau,y],pph=pph,gall=gall,rows=rows,F6=F6,rat=rat,sva=sva,mar=mar,
                    T=T,K=K,H7=H7,lam=lam,s=s,q=q,first=first,rem=rem,sur=z[6],p8=p8,d8=d8,piv=piv,
                    d7=d7,d0=d0,d1=d1,rhs=rhs,cv=cv,den=den)
def nz_ev(a):
    nz(ev(a));return a

cs=(
    ".93732847351983000969871185395871676809490781241215784",
    "1.345481676608227618034499854934386720098649396208953",
    ".2392481184720893311927084260629189520806321542582436",
)
dim=3
def jac(xx):
    z=[D(p,[I if i==j else Z for i in range(6)])for j,p in enumerate(xx)]
    return arb_mat([v.d[:dim]for v in fn(*z)])
cen=[B(s).mid()for s in cs]
for _ in range(5):
    d=jac(cen).inv()*arb_mat([[v]for v in fn(*cen)])
    assert all(abs(z)<B("1e-5")for z in d),list(d)
    cen=[(u-v).mid()for u,v in zip(cen,d)]
radius=B("1e-45")
box=[p+arb(0,radius.upper())for p in cen]
P0=jac(cen).inv()
PC=arb_mat([[P0[i,j].mid()for j in range(dim)]for i in range(dim)])
assert all(PC[i,j].is_exact()for i in range(dim)for j in range(dim))
nz(PC.det())
E=arb_mat([[I if i==j else Z for j in range(dim)]for i in range(dim)])-PC*jac(box)
k0=B("1e-5")
assert all(sum(abs(E[i,j])for j in range(dim))<k0 for i in range(dim))
dr=PC*arb_mat([[v]for v in fn(*cen)])
assert all(abs(z)+k0*radius<radius for z in dr)
d7,y,eta=box
res,o=fn(*box,full=True)
for z in (*res,*o["rem"],o["first"],o["sur"]):eq(z)
assert B(".93732")<d7<B(".93734") and B("1.34548")<y<B("1.34549")
assert B(".23924")<eta<B(".23926")
assert B(".05165")<o["q"]<B(".05166") and B("-.82300")<o["s"]<B("-.82298")
assert B("-.000071")<o["p8"]<B("-.000069") and B("5.274")<o["d8"]<B("5.276")
assert B("-.0947")<o["piv"]<B("-.0945")
assert B("-.01782")<o["gall"][7]<B("-.01781")
for r,t,z in zip(o["d0"],o["d1"],o["rhs"]):eq(o["p8"]*r+o["d8"]*t-z)
eq(sum(c/g for c,g in zip(o["cv"],o["gall"][1:])))
print("Outward three-variable contraction at the exact exterior old pair, live seventh and eighth actual taps and original marked square.")

T=arb_poly(o["T"]);X=arb_poly([0,1])
extra=[root(T,l,r,Q("1e-36"))for l,r in ((".0907",".0909"),(".5412",".5415"),(".9248",".9251"))]
xa=[*o["pph"],I,b,a,*extra]
assert len(xa)==14
for i,t in enumerate(xa):
    nz(o["lam"](t/eta))
    for u in xa[:i]:assert abs(t-u)>B(".0028"),(t,u)
for x in (a,b,*extra):
    eq(T(x));nz(T.derivative()(x))
assert B(".0029")<xa[7]-xa[4]<B(".0030")
om=arb_poly(hull(xa));K=o["K"]
op=arb_poly(pp([Z,-K,K],pp(o["H7"],o["T"])))
for d in (om-op).coeffs():eq(d)
Iv=[nz(pe(int0(hull(xa[:i]+xa[i+1:])),I))for i in range(14)]
w=[u/nz(om.derivative()(t))for t,u in zip(xa,Iv)]
assert all(abs(u)>B("1.1e-11")for u in w),w
g=[Z if i in (0,8,9)else nz(K*t*o["lam"](t/eta)/u)for i,(t,u) in enumerate(zip(xa,Iv))]
for a0,b0 in zip(g,o["gall"]):eq(a0-b0)
for i in (*range(1,8),*range(10,14)):eq(Iv[i]*g[i]-K*xa[i]*o["lam"](xa[i]/eta))
for m in range(14):eq(dot(w,[t**m for t in xa])-I/(m+1))
err=dot(w,[t**14 for t in xa])-I/15
assert B("-9.086e-8")<err<B("-9.083e-8")
print("Fourteen exact signed scalar moments, eleven live original height identities, strict scalar size-fifteen mismatch, and clock gaps > .0028.")

# Independent physical chronological dot products with the signed weights.
r6=psub([0,0,0,0,0,0,1],o["F6"])[:6]
for i,(rk,t,gi) in enumerate(zip(o["rows"],o["ys"],g)):
    assert len(rk)==i+1
    raw=[eta*w[i]*z/nz(w[j])for j,z in enumerate(rk)]+[Z]*(7-i)
    assert len(raw)==8 and all(z==0 for z in raw[i+1:])
    sc=lambda f:dot(raw,[w[j]*f(y0,g[j])for j,y0 in enumerate(o["ys"])])/(eta*w[i])
    for m,v in enumerate(o["sva"](t,gi)):eq(sc(lambda u,h:u**m)-v)
    v=pe(int0(r6),t)+gi*dot(r6,o["rat"](t))
    v+=sum(rk[j]*pe(o["F6"],o["ys"][j])for j in range(6,len(rk)))
    eq(sc(lambda u,h:u**6)-v)
    for m,v in enumerate(o["mar"](t)):eq(sc(lambda u,h:h*u**m)-gi*v)
print("Independent actual chronological replay: 56 scalar and 24 marked raw comparisons.")

old0=A["W"]["o"]["old_guard"]
def oldroot(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return root(p,"2.3668","2.3670",Q("1e-30"))
old=FunctionType(old0.__code__,{**old0.__globals__,"root":oldroot})
sc=nz(I-b);assert sc>0
zz=old((I-a)/sc,sc,[*xa[1:8],*extra])
assert B("2.3668")<zz<B("2.3670")
J5,J6p=arb_poly(jacs[5]),arb_poly(J6)
c5=-nz(J6p(b))/nz(J5(b))
for t in (a,b):eq(J6p(t)+c5*J5(t))
def monic_div(p,q):
    d,r=pd(p.coeffs(),q.coeffs())
    return arb_poly(d),r
AB=(X-a)*(X-b)
P0,r=monic_div(J6p+c5*J5,AB)
for t in r:eq(t)
RR,r=monic_div(K*T,AB)
for t in r:eq(t)
F=((X-1)*AB)**2
eq(((X*P0).integral()*F).integral()(I))
pph=[*xa[1:8],*extra]
HH=arb_poly(o["H7"])*RR
for t in (HH-arb_poly(hull(pph))).coeffs():eq(t)
IC=arb_poly([sum(om[m]/(m-j)for m in range(j+1,15))for j in range(14)])
_,rem=monic_div(P0*IC*(1/K),HH)
for t in rem[5:]:eq(t)
G=arb_poly(rem[:5])
eq(G[4]+c5*norms[5]/K);nz(G[4])
for i in (*range(1,8),11,12,13):
    t=xa[i];gi=g[i]
    eq(IC(t)-Iv[i])
    eq(G(t)*gi/o["lam"](t/eta)-t*P0(t))
q,s=o["q"],o["s"]
_,r=monic_div(G,arb_poly([eta*eta/q,s*eta/q,1]))
assert B("-49.72")<r[1]<B("-49.71")
print("Actual old 72 components and 200 rooted profiles, live restore divisors, and nonzero linear remainder of the quartic paired numerator.")
print("Only a guarded oriented scalar-plus-eight prefix and a changed ninth input pair; no ninth, completed restore or ordinary order.")
