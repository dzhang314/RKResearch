#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy
from flint import arb,arb_mat,arb_poly,ctx

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-one-high-ninth"
M=D0/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="f2941c473b2f5db42dfb63b4dcfcc09ec43e61fefbd84271b04bf3266089d376"
for l in M.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((D0/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as cap:
    A=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
D1=R/"dirk14-diffuse-d2-direct-signed-quadratic-seventh"/"SHA256SUMS"
assert sha256(D1.read_bytes()).hexdigest()=="e18cbccc0bc3e0988dd4a4bed33831b9ec4835ad86487f68fc9397c5630746f7"
for l in D1.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((D1.parent/f).read_bytes()).hexdigest()==h
for n in ("B","I","Z","D","ev","at","pp","pai","pm","psub","pe","pd","hull","dot","row","fit","jack","idiff",
          "low","det","solve","root","J6","jacs","norms","oriJ","nz","eq","exact","H","S","quad","der","int0","W"):
    globals()[n]=A[n]
psum=A["psum"]
def sixth_root(c,b,a,lo,hi):
    assert (lo,hi)==("2.768","2.770")
    return quad(c,b,a,"2.72","2.79")
lo0=A["low"]
low=FunctionType(lo0.__code__,{**lo0.__globals__,"quad":sixth_root})
ctx.dps=375
tau=exact("3.83722583465143")
d7=exact("-1/1000")
def scaled(t6,tt,ds):
    ys,gs,rows,ps,Q2,rj,jr,Ue,p,F6,c0,d0,rem,d6=low(t6)
    rho=rj[1][5]/rj[0][5]
    e=der(p)
    z=(pe(p,tt)-ds*pe(e,tt))/(pe(Ue,tt)-ds*(tt-rho))
    de=(tt-rho)*z-pe(e,tt)
    l5=F6[1:]
    alpha=-ds*ds*de/(z*Ue[2]*pe(l5,tt)+ds*ds*de*tt*tt)
    def lamdata(s):
        q=alpha*(1+s*tt)
        lam=[1,s,q]
        P=[pp(lam,p)for p in ps[:5]]+[pd(pp(lam,ps[5]),l5)[1]]
        Q=[pp(lam,H),pp(lam,S),pd(pp(lam,Q2),l5)[1]]
        U=[psub(z,psum(pm(p,a)for p,a in zip(P,r)))for z,r in zip(Q,rj)]
        As=z*(pe(U[2],tt)-rho*pe(U[1],tt)-tt*pe(lam,tt)*pe(Ue,tt))+pe(lam,tt)*pe(int0(p),tt)
        return As,q,lam,P,Q,U
    u0=lamdata(Z)[0];u1=lamdata(I)[0];s=-u0/(u1-u0)
    J,q,lam,P,Q,U=lamdata(s)
    return ys,gs,rows,F6,rj,jr,rho,z,s,q,lam,P,Q,U,rem,d6,J
def fn(t6,y,eta,a,b,x,full=False):
    ys,gs,rows,F6,rj,jr,rho,g7,s,q,ll,PP,QQ,U,rem,d6,proof0=scaled(t6,tau,d7)
    lam=lambda y:pe(ll,y)
    ra=lambda y:[pe(p,y)/lam(y)for p in PP]
    sva=lambda t,g:[t**(j+1)/(j+1)+g*p for j,p in enumerate(ra(t))]
    mar=lambda y:[pe(p,y)/lam(y)for p in QQ]
    rows.append(row([t-d7*tau**j for j,t in enumerate(sva(tau,g7))],ys)+[d7])
    d0=[g7*tau**j-pe(r,tau)for j,r in enumerate(rj)]
    u0=[y**j for j in range(3)]
    r0=[pe(p,y)for p in rj]
    v0=[pe(p,y)/lam(y)for p in U]
    k0=[pe(p,y)for p in jr]
    a2=det(list(map(list,zip(d0,u0,v0))))
    b2=-det(list(map(list,zip(d0,u0,k0))))-det(list(map(list,zip(d0,r0,v0))))
    c2=det(list(map(list,zip(d0,r0,k0))))
    g8=quad(c2,b2,a2,".0973",".0975")
    d1=[g8*a-b for a,b in zip(u0,r0)]
    rhs=[g8*a-b for a,b in zip(v0,k0)]
    se=rhs[1]-rho*rhs[0];sa=rhs[2]-rho*rhs[1]
    p8=(y*se-sa)/((y-tau)*(d0[1]-rho*d0[0]))
    d8=(sa-tau*se)/((y-tau)*(d1[1]-rho*d1[0]))
    row8= row([t-p8*tau**j-d8*y**j for j,t in enumerate(sva(y,g8))],ys)+[p8,d8]
    rows.append(row8)
    yall=[*ys,tau,y];gall=[*gs,g7,g8]
    proper=yall[1:];kp=gall[1:]
    pph=[eta*t for t in yall]
    H7=hull(pph[1:]);D7=der(hull(proper));D7p=der(H7)
    di=sum(t*lam(t)*pe(J6,eta*t)/(g*pe(D7,t))for t,g in zip(proper,kp))
    c=[-x*lam(t)/(g*pe(D7p,x))for x,t,g in zip(pph[1:],proper,kp)]
    z=[sum(c0*pe(p,x)for x,c0 in zip(pph[1:],c))/u for p,u in zip(jacs,norms)]
    T=psum(pm(p,t)for p,t in zip(jacs[:6],z[:6]));K=1/T[5]
    O=pp([0,-K,K],pp(H7,T))
    y9=x/eta
    card=idiff(O,x)
    g9=K*x*lam(y9)/card
    w8=idiff(O,pph[7])/pe(der(O),pph[7])
    B3=hull([1,a,b]);F=pp(B3,B3);JF=int0(F)
    ori=pe(oriJ,b)*(pe(JF,a)-pe(JF,I))-pe(oriJ,a)*(pe(JF,b)-pe(JF,I))
    R,rr=pd(pm(T,K),hull([a,b]))
    V=[der(B3),[0]+der(B3),B3]
    Mp=[pd(q,R)[1]if len(q)>=len(R)else q+[0]*(3-len(q))for q in V]
    Lp=solve(Mp,[pe(p,pph[7])for p in V])
    cf=pe(B3,pph[7])*x*pe(H7,x)*dot(Lp,[R[1]+R[2]*x+x*x,R[2]+x,1])/card
    dt=[tau,y,y9];dg=[g7,g8,g9]
    M=[[g*t**j-pe(r,t)for t,g in zip(dt,dg)]for j,r in enumerate(rj)]
    d=solve(M,[g9*pe(p,y9)/lam(y9)-pe(z,y9)for p,z in zip(U,jr)])
    rows.append(row([p-dot(d,[t**j for t in dt])for j,p in enumerate(sva(y9,g9))],ys)+d)
    f0=[g/lam(t)for t,g in zip(yall,gall)]
    f4=[h*t**4 for h,t in zip(f0,yall)]
    h9=g9/lam(y9);debts=[]
    for f,h in ((f0,h9),(f4,h9*y9**4)):
        B=fit([dot(rows[i],f[:i+1])/f0[i]for i in range(1,7)],yall[1:7])
        dep=w8*(dot(rows[7],f)-f0[7]*pe(B,y))
        debts.append(dot(rows[8],[*f,h])-h9*pe(B,y9)+dep*cf)
    en=[di*100,K*pe(T,a),K*pe(T,b),K*pe(T,x),ori*10**7,100*(s*debts[1]-debts[0]/s**3)]
    if full:
        return en,dict(T=T,K=K,q=q,s=s,lam=lam,pph=pph,gall=gall,g9=g9,rows=rows,defects=debts,
                    rem=rem,rr=rr,sur=z[6],first=proof0,det=det(M),alloc=det(Mp),h8=2*a2*g8+b2,
                    p8=p8,d8=d8,d6=d6,phys=O,F=F,F6=F6,rat=ra,sva=sva,mark=mar,pairR=R)
    return en

cs=[
"11.266384574080654563350165770112725141965901912999284",
"1.0648917253539134713839446256330029205488485839822452",
".19516605840207499977513237735674224126752548999816978",
".075184766251953039636826214349263864479852737272468804",
".54802064472346985683435377540331090638291991771124372",
".25131122369984212413150152988273565568939885126412697",
]
n=6
def jac(zz):
    parts=[D(z,[I if i==j else Z for i in range(n)])for j,z in enumerate(zz)]
    return arb_mat([q.d for q in fn(*parts)])
cen=[B(s).mid()for s in cs]
for _ in range(5):
    C=jac(cen).inv()*arb_mat([[p]for p in fn(*cen)])
    assert all(abs(p)<B("1e-6")for p in C)
    cen=[(a-b).mid()for a,b in zip(cen,C)]
rad=B("1e-45")
box=[a+arb(0,rad.upper())for a in cen]
P0=jac(cen).inv()
P=arb_mat([[P0[i,j].mid()for j in range(n)]for i in range(n)])
nz(P.det())
N0=arb_mat([[I if i==j else Z for j in range(n)]for i in range(n)])-P*jac(box)
k=B("1e-5")
assert all(sum(abs(N0[i,j])for j in range(n))<k for i in range(n))
D8=P*arb_mat([[t]for t in fn(*cen)])
assert all(abs(t)+k*rad<rad for t in D8)
t6,y,eta,a,b,x=box
ff,o=fn(*box,full=True)
for t in (*ff,*o["rem"],*o["rr"],o["sur"],o["first"]):eq(t)
s,q=o["s"],o["q"];lam=o["lam"]
assert B("5.28e-8")<q<B("5.30e-8")
assert B("1.63e-9")<o["p8"]<B("1.65e-9") and B(".00192")<o["d8"]<B(".00193")
nz(s*(s*s-2*q));nz(o["h8"]);nz(o["det"]);nz(o["alloc"])
assert B(".01580")<o["defects"][0]<B(".01581")
print("Outward six-variable contraction, genuine nonzero quadratic, seventh self and eighth taps, live marked and allocation pivots.")

T=arb_poly(o["T"]);X=arb_poly([0,1])
ft=[root(T,*p,Q("1e-29"))for p in ((".7615",".765"),(".9238",".9255"))]
xall=[*o["pph"],I,b,a,x,*ft]
assert len(xall)==14
for i,t in enumerate(xall):
    nz(lam(t/eta))
    for z in xall[:i]:assert abs(z-t)>B(".00885")
om=arb_poly(hull(xall))
for t in (om-arb_poly(o["phys"])).coeffs():eq(t)
Iv=[nz(pe(int0(hull(xall[:i]+xall[i+1:])),I))for i in range(14)]
w=[u/nz(om.derivative()(t))for u,t in zip(Iv,xall)]
assert all(abs(t)>B("2.67e-11")for t in w)
g=[Z if i in (0,8,9)else nz(o["K"]*t*lam(t/eta)/u)for i,(t,u) in enumerate(zip(xall,Iv))]
for i,t in enumerate(o["gall"]):eq(g[i]-t)
eq(g[11]-o["g9"])
for i in (*range(1,8),*range(10,14)):eq(Iv[i]*g[i]-o["K"]*xall[i]*lam(xall[i]/eta))
for j in range(14):eq(dot(w,[t**j for t in xall])-I/(j+1))
err=nz(dot(w,[t**14 for t in xall])-I/15)
assert B("-2.928e-8")<err<B("-2.925e-8")
print("All fourteen scalar moments and eleven live original quadratic-cofactor identities and strict size-fifteen scalar failure.")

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
eq(s*deps[1]-deps[0]/s**3)
assert B(".01580")<deps[0]<B(".01581")
print("True projected combination of h and hY^4 paid at ninth; strict separate h mismatch survives.")

J5=arb_poly(jacs[5]);J6p=arb_poly(J6);J7=arb_poly(list(map(exact,jack(7))))
ma=arb_mat([[J5(t),J6p(t)]for t in (a,b)])
nz(ma.det());nz(J6p(b))
c5,c6=ma.solve(arb_mat([[-J7(t)]for t in (a,b)]))
pr,r=W["divmon"](J7+c6*J6p+c5*J5,(X-a)*(X-b))
for t in r:eq(t)
eq(((X*pr).integral()*arb_poly(o["F"])).integral()(I))
def oldroot(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return root(p,"1.4925","1.496",Q("1e-22"))
old0=W["o"]["old_guard"]
old=FunctionType(old0.__code__,{**old0.__globals__,"root":oldroot})
sc=nz(I-b)
assert B("1.4925")<old((I-a)/sc,sc,[*xall[1:8],*xall[11:]])<B("1.496")
print("True oriented old paired primitive, original 72 and 200 old comparisons and physical restore divisors.")
print("No full ninth high closure, completed restore or ordinary bound.")
