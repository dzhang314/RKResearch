#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
from types import FunctionType
import runpy
from flint import arb,arb_mat,arb_poly,ctx

R=Path(__file__).resolve().parents[1]
D=R/"dirk14-diffuse-d2-direct-signed-double-echo-level"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="844ddeea0e3db36ba21c319a2a2134f80aa3f3c2a1c74bfad5ede32b0b8b31c6"
for l in M.read_text().splitlines():
    h0,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    L=runpy.run_path(str(D/"replay.py"))
assert cap.getvalue()==(D/"expected.txt").read_text()
cp=R/"dirk14-diffuse-d2-nonlinear-g-seven-zero-self-seven"/"circuit.py"
assert sha256(cp.read_bytes()).hexdigest()=="a406342a6af1fc16a0813a4ff08e3578d9d2fa0db11fcf0418ece5c65695ff3e"
C=runpy.run_path(str(cp))
for n in ("pp","pai","pm","psub","pe","pd","hull","dot","row","fit","jack"):
    globals()[n]=C[n]
B,I,Z,wb,ap,root=(L[n]for n in ("B","I","Z","wb","ap","root"))
ctx.dps=375
v=L["v"];W=L["W"]
n=6
def nz(t):
    assert 0 not in t,t
    return t
def eq(a):
    assert 0 in a and abs(a)<B("1e-8"),a
class D:
    def __init__(self,x,d=None):self.x=B(x)if not isinstance(x,arb) else x;self.d=[Z]*n if d is None else d
    def __neg__(a):return D(-a.x,[-q for q in a.d])
    def __add__(a,b):
        b=co(b);return D(a.x+b.x,[u+v for u,v in zip(a.d,b.d)])
    __radd__=__add__
    def __sub__(a,b):return a+-co(b)
    def __rsub__(a,b):return co(b)+-a
    def __mul__(a,b):
        b=co(b);return D(a.x*b.x,[u*b.x+a.x*v for u,v in zip(a.d,b.d)])
    __rmul__=__mul__
    def __truediv__(a,b):
        b=co(b);d=nz(b.x);z=a.x/d
        return D(z,[(u-z*v)/d for u,v in zip(a.d,b.d)])
    def __rtruediv__(a,b):return co(b)/a
    def __pow__(a,k):
        assert isinstance(k,int) and k>=0
        if not k:return D(I)
        return D(a.x**k,[k*a.x**(k-1)*v for v in a.d])
    def sqrt(a):
        assert a.x>0
        r=a.x.sqrt()
        return D(r,[q/(2*r)for q in a.d])
def co(x):return x if isinstance(x,D) else D(x)
def ev(x):return x.x if isinstance(x,D) else x
def at(lo,x,hi):return B(lo)<ev(x)<B(hi)
def int0(p):return [Z]+[a*I/(j+1)for j,a in enumerate(p)]
def der(p):return [a*j for j,a in enumerate(p)if j]
def psum(xs):
    p=[0]
    for q in xs:p=pai(p,q)
    return p
def det(M):
    p=0
    for j in permutations(range(3)):
        sig=(-1)**sum(j[r]>j[s]for r in range(3)for s in range(r+1,3))
        p+=sig*M[0][j[0]]*M[1][j[1]]*M[2][j[2]]
    return p
def solve(M,H):
    d=det(M);nz(ev(d))
    return [det([[H[i]if j==k else M[i][j]for j in range(3)]for i in range(3)])/d for k in range(3)]
def quad(c,b,a,lo,hi):
    d=b*b-4*a*c
    assert ev(d)>0
    nz(ev(a))
    z=[(-b+d.sqrt())/(2*a),(-b-d.sqrt())/(2*a)]
    r=[u for u in z if at(lo,u,hi)]
    assert len(r)==1
    return r[0]
def exact(x):return B(Q(x))
Y=[0,1]
qj=[jack(i)for i in range(7)]
mu=lambda n:Q(1,(n+2)*(n+3))
jacs=[[exact(c)for c in p]for p in qj]
norms=[exact(sum(a*b*mu(i+j)for i,a in enumerate(p)for j,b in enumerate(p)))for p in qj]
J6=jacs[-1]
oriJ=pm(pp([I,-I],J6),-I/7)
o5=list(map(wb,L["z6"][:5]))
g5=list(map(wb,L["g0"][:5]))
P5=[ap(p).coeffs()for p in v["ps"][:5]]
H,S=[ap(v[k]).coeffs()for k in ("H","S0")]
A5=[[wb(a)for a in r]for r in v["A"][:5]]
def low(t6):
    ys,gs,rows,ps=o5[:],g5[:],A5[:],P5[:]
    r0,r1=[fit([g*t**j for t,g in zip(ys,gs)],ys)for j in range(2)]
    U0,U1=[pe(psub(p,psum(pm(q,a)for q,a in zip(ps,r))),t6)for p,r in ((H,r0),(S,r1))]
    a,b=pe(r0,t6),pe(r1,t6)
    J0,J1=[pe(int0(r),t6)for r in (r0,r1)]
    g6=quad(a*J1-b*J0,b*U0-a*U1+t6*J0-J1,U1-t6*U0,"2.768","2.770")
    d6=(g6*U0-J0)/(g6-a)
    rows.append(row([t6**(j+1)/(j+1)+g6*pe(p,t6)-d6*t6**j for j,p in enumerate(ps)],ys)+[d6])
    ys.append(t6);gs.append(g6)
    ps.append(fit([(dot(rows[i],[x**5 for x in ys[:i+1]])-ys[i]**6/6)/gs[i]for i in range(1,6)],ys[1:]))
    rj=[fit([g*t**j for t,g in zip(ys,gs)],ys)for j in range(3)]
    jr=list(map(int0,rj))
    rho=rj[1][5]/rj[0][5]
    e=psub(rj[1],pm(rj[0],rho))[:5]
    Ue=psub(psub(S,pm(H,rho)),psum(pm(p,a)for p,a in zip(ps,e)))
    P0=int0(e)
    Q2=fit([dot(rows[i],[g*t*t for t,g in zip(ys[:i+1],gs[:i+1])])/gs[i]for i in range(1,6)],ys[1:])
    U20=psub(Q2,psum(pm(p,a)for p,a in zip(ps,rj[2])))
    F6=hull(ys)
    C,rem=pd(psub(pp(P0,U20),pp(Ue,jr[2])),[0]+F6)
    D=psub(pm(P0[2:],U20[4]),[0]+C)[:3]
    return ys,gs,rows,ps,Q2,rj,jr,Ue,P0,F6,C,D,rem,d6
def idiff(O,x):
    powers=[x**j for j in range(len(O)-1)]
    return sum(O[m]*sum(powers[j]/(m-j) for j in range(m))for m in range(1,len(O)))
def fn(t6,s,eta,a,b,x,full=False):
    ys,gs,rows,ps,Q2,rj,jr,Ue,P0,F6,c0,d0,rem,d6=low(t6)
    level=psub(c0,pm(d0,s))
    echo=[quad(*level,"3.836","3.838"),quad(*level,"1.057","1.059")]
    heights=[pe(P0,y)/pe(Ue,y)for y in echo]
    L5=F6[1:]
    p4=ps[5][4]
    lam=lambda y:1+s*y
    def ratios(t):return [pe(p,t)-(s*p4*pe(L5,t)/lam(t)if j==5 else 0)for j,p in enumerate(ps)]
    def sval(t,g):return [t**(j+1)/(j+1)+g*p for j,p in enumerate(ratios(t))]
    def mval(t):return [pe(H,t),pe(S,t),pe(Q2,t)-s*Q2[4]*pe(L5,t)/lam(t)]
    for y,g in zip(echo,heights):
        rows.append(row(sval(y,g),ys)+[0]*(len(rows)-5))
    prior=[*ys,*echo];gprior=[*gs,*heights]
    physical=[eta*y for y in prior];H7=hull(physical[1:])
    D7=der(hull(prior[1:]))
    dilation=sum(y*lam(y)*pe(J6,eta*y)/(g*pe(D7,y))for y,g in zip(prior[1:],gprior[1:]))
    D7p=der(H7)
    w0=[-x*lam(y)/(g*pe(D7p,x))for x,y,g in zip(physical[1:],prior[1:],gprior[1:])]
    Tk=[sum(z*pe(p,x)for z,x in zip(w0,physical[1:]))/u for p,u in zip(jacs,norms)]
    T=psum(pm(p,z)for p,z in zip(jacs[:6],Tk[:6]))
    K=1/T[5]
    Omega=pp([0,-K,K],pp(H7,T))
    y9=x/eta
    card=idiff(Omega,x)
    g9=K*x*lam(y9)/card
    w8=idiff(Omega,physical[7])/pe(der(Omega),physical[7])
    B3=hull([1,a,b]);F=pp(B3,B3);JF=int0(F)
    ori=pe(oriJ,b)*(pe(JF,a)-pe(JF,I))-pe(oriJ,a)*(pe(JF,b)-pe(JF,I))
    R,er=pd(pm(T,K),hull([a,b]))
    vs=[der(B3),[0]+der(B3),B3]
    V=[pd(q,R)[1]if len(q)>=len(R) else q+[0]*(3-len(q))for q in vs]
    L=solve(V,[pe(p,physical[7])for p in vs])
    pole=pe(B3,physical[7])*x*pe(H7,x)*dot(L,[R[1]+R[2]*x+x*x,R[2]+x,1])/card
    donor=[*echo,y9];gdonor=[*heights,g9]
    M=[[g*t**j-pe(q,t)for t,g in zip(donor,gdonor)]for j,q in enumerate(rj)]
    rat=ratios(y9);mv=mval(y9)
    delta=solve(M,[g9*(z-dot(r,rat))-pe(j,y9)for z,r,j in zip(mv,rj,jr)])
    r9=row([z-dot(delta,[t**j for t in donor])for j,z in enumerate(sval(y9,g9))],ys)+delta
    f1=[g/lam(y)for g,y in zip(gprior,prior)]
    f2=[g*y**3 for g,y in zip(gprior,prior)]
    h9=g9/lam(y9); F9=[h9,g9*y9**3]
    debt=[]
    for f,u in zip((f1,f2),F9):
        B=fit([dot(rows[i],f[:i+1])/f1[i]for i in range(1,7)],prior[1:7])
        delta8=w8*(dot(rows[7],f)-f1[7]*pe(B,prior[7]))
        debt.append(dot(r9,[*f,u])-h9*pe(B,y9)+delta8*pole)
    es=[dilation*100,K*pe(T,a),K*pe(T,b),K*pe(T,x),ori*10**7,debt[1]*100]
    if full:
        return es,dict(rows=[*rows,r9],T=T,K=K,Omega=Omega,prior=prior,pph=physical,gprior=gprior,
                       y9=y9,g9=g9,det=det(M),alloc=det(V),f1=f1,f2=f2,Fs=F9,mval=mval,sval=sval,
                       debt=debt,rem=rem,er=er,lvl=level,sur=Tk[6],d6=d6,ps=ps,ratios=ratios,F6=F6,
                       taps=delta,dilation=dilation,heights=heights,echo=echo,H7=H7,R=R,F=F)
    return es

cs=[
"11.3102290350630343188886735622917730859010532077103745",
"-.794667416017328606565711621021759684918284186046547612",
".195103681932836935534548369542592462720382236521898955",
".0751994877290709643987856219713013816943354390111246496",
".547763258183890865531046235272283234119871628811068766",
".251263889391429082800729103955093281112080727512481945",
]
def jac(xs):
    v=[D(t,[I if i==j else Z for i in range(n)])for j,t in enumerate(xs)]
    return arb_mat([q.d for q in fn(*v)])
cen=[B(x).mid()for x in cs]
for _ in range(5):
    rough=jac(cen).inv()*arb_mat([[f]for f in fn(*cen)])
    assert all(abs(q)<B("1e-6")for q in rough),list(rough)
    cen=[(x-d).mid()for x,d in zip(cen,rough)]
radius=B("1e-45");box=[x+arb(0,radius.upper())for x in cen]
H0=jac(cen).inv()
PC=arb_mat([[H0[i,j].mid()for j in range(n)]for i in range(n)])
assert all(PC[i,j].is_exact()for i in range(n)for j in range(n))
nz(PC.det())
E=arb_mat([[I if i==j else Z for j in range(n)]for i in range(n)])-PC*jac(box)
k0=B("1e-7")
assert all(sum(abs(E[i,j])for j in range(n))<k0 for i in range(n))
dr=PC*arb_mat([[f]for f in fn(*cen)])
assert all(abs(z)+k0*radius<radius for z in dr)
t6,s,eta,a,b,x=box
assert B("11.3102")<t6<B("11.3103") and B(".19510")<eta<B(".19511")
res,o=fn(*box,full=True)
for f in res:eq(f)
for f in (*o["rem"],*o["er"],o["sur"]):eq(f)
assert B(".00469")<o["det"]<B(".00470") and B(".00249")<o["alloc"]<B(".00250")
assert B("-.00517")<o["g9"]<B("-.00515")
assert B(".01621")<o["debt"][0]<B(".01622")
nz(o["d6"])
print("Outward six-variable contraction, both live causal squares; exact second high equality and strict first high failure.")

T=arb_poly(o["T"]);X=arb_poly([0,1])
qextra=[root(T,*p,Q("1e-29"))for p in ((".76247",".76250"),(".92433",".92437"))]
xall=[*o["pph"],I,b,a,x,*qextra]
assert len(xall)==14
for i,z in enumerate(xall):
    nz(1+s*z/eta)
    for t in xall[:i]:assert abs(z-t)>B(".0088"),(z,t)
assert B(".00887")<xall[4]-x<B(".00888")
assert B(".01382")<xall[12]-xall[6]<B(".01385")
omb=arb_poly(hull(xall))
for z in (omb-arb_poly(o["Omega"])).coeffs():eq(z)
Iv=[nz(pe(int0(hull(xall[:i]+xall[i+1:])),I))for i in range(14)]
w=[q/nz(omb.derivative()(z))for q,z in zip(Iv,xall)]
assert all(abs(z)>B("2.53e-11")for z in w)
gg=[Z if i in (0,8,9) else nz(o["K"]*z*(1+s*z/eta)/q)for i,(z,q)in enumerate(zip(xall,Iv))]
for j in (*range(1,8),*range(10,14)):eq(Iv[j]*gg[j]-o["K"]*xall[j]*(1+s*xall[j]/eta))
for j,u in enumerate(o["gprior"]):eq(gg[j]-u)
eq(gg[11]-o["g9"])
for j in range(14):eq(dot(w,[z**j for z in xall])-I/(j+1))
err=nz(dot(w,[z**14 for z in xall])-I/15)
assert B("-2.980e-8")<err<B("-2.978e-8")
print("Fourteen original scalar moments and eleven physical affine identities at nonconfluent live weights; strict size-fifteen scalar failure.")

idx=[*range(8),11]
ys=[xall[i]/eta for i in idx];gs=[gg[i]for i in idx];ws=[w[i]for i in idx]
A=o["rows"];F6=o["F6"];r6=psub([0,0,0,0,0,0,1],F6)[:6]
for i,(rk,y,g) in enumerate(zip(A,ys,gs)):
    rw=[eta*ws[i]*a/nz(ws[j])for j,a in enumerate(rk)]+[Z]*(len(A)-len(rk))
    assert len(rw)==9 and all(z==0 for z in rw[i+1:])
    sc=lambda f:dot(rw,[w*f(t,h)for w,t,h in zip(ws,ys,gs)])/(eta*ws[i])
    for j,z in enumerate(o["sval"](y,g)):eq(sc(lambda t,h:t**j)-z)
    z=pe(int0(r6),y)+g*dot(r6,o["ratios"](y))
    if i==8:z+=dot(o["taps"],[pe(F6,t)for t in ys[6:]])
    eq(sc(lambda t,h:t**6)-z)
    for j,z in enumerate(o["mval"](y)):eq(sc(lambda t,h:h*t**j)-g*z)
assert A[6][6]==A[7][6]==A[7][7]==0
print("All 63 original scalar and 27 marked reads on nine literal causal rows; both echo selfs and intervening tap zero.")

U0=[arb_poly(der(o["F"])),arb_poly([0]+der(o["F"])),arb_poly(o["F"])]
qids=(11,12,13)
M=[[d(xall[i])for i in qids]for d in U0]
tall=[z/eta for z in xall]
hh=[g/nz(1+s*t)for g,t in zip(gg,tall)]
two=[hh,[g*t**3 for g,t in zip(gg,tall)]]
for j,f in enumerate(two):
    base=fit([dot(A[i],f[:i+1])/nz(hh[i])for i in range(1,7)],tall[1:7])
    q=[h*pe(base,t)for h,t in zip(hh,tall)]
    tru=dot(A[7],f[:8]);dep=w[7]*(tru-q[7])
    c=solve(M,[-dep*d(xall[7])for d in U0])
    q[7]=tru
    for i,u in zip(qids,c):q[i]+=u/nz(w[i])
    for d in U0:eq(sum(w[i]*d(xall[i])*q[i]for i in (*range(8),*qids)))
    debt=dot(A[-1],[f[i]for i in idx])-q[11]
    eq(debt-o["debt"][j])
    if j==1:eq(debt)
    else:assert B(".01621")<debt<B(".01622")
print("Independent raw signed target allocation binds the paid gY^3 comparison and the strict h mismatch.")

J5=arb_poly(jacs[5]);J6p=arb_poly(J6);J7=arb_poly(list(map(exact,jack(7))))
mat=arb_mat([[J5(z),J6p(z)]for z in (a,b)])
nz(mat.det());nz(J6p(b))
c5,c6=mat.solve(arb_mat([[-J7(z)]for z in (a,b)]))
qq,rr=W["divmon"](J7+c6*J6p+c5*J5,(X-a)*(X-b))
for z in rr:eq(z)
eq(((X*qq).integral()*arb_poly(o["F"])).integral()(I))
def oldroot(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return root(p,"1.4931","1.4934",Q("1e-22"))
old0=W["o"]["old_guard"]
old=FunctionType(old0.__code__,{**old0.__globals__,"root":oldroot})
sc=nz(I-b)
assert B("1.4931")<old((I-a)/sc,sc,[*xall[1:8],*xall[11:]])<B("1.4934")
print("Live old orientation and paired primitive, old 72 literal components and 200 rooted profiles and restore divisors.")
print("One projected high comparison paid at ninth, not a completed high projection, restore or ordinary stage bound.")
