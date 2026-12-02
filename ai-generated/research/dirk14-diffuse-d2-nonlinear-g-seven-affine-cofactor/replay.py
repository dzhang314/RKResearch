#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy,sys
R=Path(__file__).resolve().parents[1]
P=R/"dirk14-diffuse-d2-nonlinear-g-seven-zero-self-seven"
m=P/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="19abb123d6b18604e9751c0fbd799cc0b44f12c50df001347f70929d3b4c08ba"
for l in m.read_text().splitlines():
    h,f=l.split(maxsplit=1);assert sha256((P/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
with redirect_stdout(StringIO()) as f:
    V=runpy.run_path(str(P/"replay.py"))
assert f.getvalue()==(P/"expected.txt").read_text()
from circuit import low,jac,polyTs,extend,dets,fit,hull,pp,pai,pm,psub,pd,pe,dot,rsump,row,J
B,I,Z,Y,nz,close,D,root,ap,am,ctx=[V[z]for z in
    ("B","I","Z","Y","nz","close","D","root","arb_poly","arb_mat","ctx")]
from flint import arb
v0=B("137/100")
def fn(a,b0,h,b,t,whole=False):
    one=a*0+1;r,u,v=one*2/3,one*3/4,one*137/100
    es,ys,gs,A,ps,H,S,k=low(r,u,v,a,b0)
    rr,G,m,F7,al,be,p=jac(ys,gs,h,b)
    T=polyTs(G,ps)
    xf,zs,A6,T6,pivot,*_=extend(ys,A,T,G,[H,S],t)
    out=[es[0],A[-1][-1],*rr,*xf]
    if whole:
        return out,dict(es=es,ys0=ys,gs=gs,A0=A,ps=ps,H=H,S=S,G=G,m=m,F7=F7,
                        alpha=al,beta=be,ys=zs,A=A6,T=T6,pivots=[k,p,pivot])
    return out
cs=[
"0.156707556503515960582421639937456757805140747295904178645228068297607666010579148709583042923478772",
"0.202756909152866176829476627177227087090618275942206184049833797614668790234548340674746983852813197",
"0.415267129195159148866754659991031828674055738564543682186936632541229595392374186036006221453224081",
"0.378015139116244676320656601483547123736015606852669657753565624331113765278215060025417832491322796",
"1.4934153628726856292094521406239284365235782053199947756502239315851608236855788770123427989020822",
]
ctx.dps=260
rad=B("1e-78")
X=[arb(x,"1e-78")for x in cs]
def jacobian(x):
    d=[D(v,[I if i==j else Z for j in range(7)])for i,v in enumerate(x)]
    return am([f.d[:5]for f in fn(*d)])
C0=jacobian(list(map(B,cs))).inv()
C=am([[C0[i,j].mid()for j in range(5)]for i in range(5)])
assert all(C[i,j].is_exact()for i in range(5)for j in range(5))
nz(C.det())
Q=am([[I if j==i else Z for j in range(5)]for i in range(5)])-C*jacobian(X)
k=B("1e-27")
assert all(sum((abs(Q[i,j])for j in range(5)),Z)<k for i in range(5))
du=C*am([[x.x]for x in fn(*map(D,cs))])
assert all(abs(du[i,0])+k*rad<rad for i in range(5))
a,b0,h,b,t6=X
res,U=fn(*X,whole=True)
for z in [*res,*U["es"]]:close(z)
for z in U["pivots"]:nz(z)

# The generic fifth square is deflated by actual self, not a resultant.
old4=U["ys0"][:4]
F4=hull(old4)
g4=fit(U["gs"][:4],old4)
L4=psub(U["H"],rsump([pm(p,c)for p,c in zip(U["ps"],g4)]))
assert len(L4)==2
nz(1+L4[1]);nz(pe(L4,v0))
Jp=lambda p:[Z]+[u/(i+1)for i,u in enumerate(p)]
k4=g4[3]*(I/4-L4[1])
for u in psub(Jp(g4),pai(pp(L4,g4),pm(F4,k4))):close(u)
print("Five-dimensional outward root with live original fifth primitive guard, actual zero fifth self, and all genuine first-six equations.")

ys,A,T,G,H,S=(U[z]for z in ("ys","A","T","G","H","S"))
Q2=fit([dot(w,[pe(G,y)*y*y for y in ys[:i+1]])/nz(pe(G,ys[i]))for i,w in enumerate(A)if i],ys[1:])
ks,qr,ea,C0,F6=dets(ys,T,G,[H,S,Q2])
r0,r1,r2=[r for _,r in qr]
q0,q1,q2=[q for q,_ in qr]
a5=nz(r0[5]);rho=r1[5]/a5;nz(pe(F6,rho))
e=psub(r1,pm(r0,rho));close(e[-1]);e=e[:5]
Ue=fit([pe(Jp(e),y)/nz(pe(G,y))for y in ys[1:]],ys[1:])
for z in Ue[3:]:close(z)
Ue=Ue[:3];ce=pe(Ue,rho);ell=[Ue[1]+rho*Ue[2],Ue[2]]
nz(1+ell[1])
eq=psub(q1,pm(q0,rho))
ee=pai(pp(ell,eq),pm(q0,ce))
nz(ee[3])
for z in psub(psub(ea[1],pm(ea[0],rho)),pp(F6,ee)):close(z)
t=root(ap(ee),".13970",".13975",F("1e-57"))
nz(pe(F6,t));nz(pe(q0,t));nz(pe(eq,t))
assert B(".13972")<t<B(".13973")
P5=fit([(dot(w,[x**5 for x in ys[:i+1]])-ys[i]**6/6)/nz(pe(G,ys[i]))
         for i,w in enumerate(A)if i],ys[1:])
p4=nz(P5[4]);assert B("3.77")<p4<B("3.79")
a0=pe(ea[0],t)
L5=hull(ys[1:])
s=-a0/nz(t*a0+pe(G,t)*p4*a5*pe(L5,t))
assert B(".05773")<s<B(".05776")
la=[I,s]
lv=lambda y:nz(pe(la,y))
P5a=psub(pp(la,P5),pm(L5,s*p4))
close(P5a[5]);P5a=P5a[:5]
Q2a=psub(pp(la,Q2),pm(L5,s*Q2[4]));close(Q2a[5]);Q2a=Q2a[:5]
Tb=[pp(la,p)for p in T[:5]]+[pai([Z]*6+pm(la,I/6),pp(G,P5a))]
Vb=[pp(la,H),pp(la,S),Q2a]
Cbar=lambda p:rsump([pm(T0,z)for T0,z in zip(Tb,p)])
AB=[psub(pp(G,vt),Cbar(rt))for (_,rt),vt in zip(qr,Vb)]
for z in AB:close(pe(z,t))
T6n=(pe(AB[0],t)/pe(q0,t)-pe(Cbar(F6[:-1]),t))/lv(t)
zt=[*ys,t]
P6=fit([lv(y)*(f-y**7/7)/nz(pe(G,y))for y,f in zip(zt[1:],
    [dot(w,[x**6 for x in zt[:i+1]])for i,w in enumerate(A)if i]+[T6n])],zt[1:])
T7=[*Tb,pai([Z]*7+pm(la,I/7),pp(G,P6))]
AA=[*A,row([pe(T0,t)/lv(t)for T0 in T7],zt)]
close(AA[-1][-1])
print("Independent cubic seventh, affine amplitude solved exactly with live top fifth defect and s in (.05773,.05776). The third true mark uses the same primitive transfer.")

mm,FF=map(ap,(U["m"],U["F7"]))
bta=U["beta"];nz(mm(b));nz(FF.derivative()(b));assert bta>B(".050")
W=ap([sum((FF[k]*I/((k+1-j)*(k+2-j))for k in range(j+1,8)),Z)for j in range(7)])
H4=ap(hull([h*x for x in ys[1:5]]))
def rem(p):
    d=[p[i]for i in range(max(p.degree()+1,6))]
    for j in range(len(d)-1,5,-1):
        u=d[j]
        for i in range(6):d[j-6+i]-=u*mm[i]
    return d[:6]
col=[rem(Y**j*W*H4)for j in range(6)]
M=am([[col[j][i]for j in range(6)]for i in range(6)]);nz(M.det())
lb=1+Y*(s/h)
V0=M.inv()*am([[I],[s/h],[Z],[Z],[Z],[Z]])
E0=ap([V0[i,0]for i in range(6)])
for z in rem(W*H4*E0-lb):close(z)
x6,x7=h*t6,h*t
p,q=E0(x6)/nz(mm(x6)),E0(x7)/nz(mm(x7))
ll=nz((q-p)/nz(x7-x6));l0=p-ll*x6;theta=-I/ll
assert B("7.80e-14")<theta<B("7.82e-14")
Ls=(E0-(l0+ll*Y)*mm)*theta
close(Ls(x6));close(Ls(x7))
ff=[root(Ls,lo,hi,F("1e-42"))for lo,hi in [(".06417",".06421"),(".20049",".20054"),
             (".58964",".58970"),(".80298",".80304"),(".93762",".93768")]]
XX=[*[h*y for y in zt],I,b,*ff];assert len(XX)==14
for j,x in enumerate(XX):
    for y in XX[:j]:assert abs(x-y)>B(".006")
    assert lb(x)>B(".99")
for x in [x6,x7,*ff]:nz(Ls.derivative()(x))
for j,x in enumerate(XX):
    if j not in (0,7,8):nz(mm(x))
poles=[root(mm,lo,hi,F("1e-54"))for lo,hi in [(".061",".064"),(".195",".202"),(".521",".541"),
               (".620",".638"),(".797",".807"),(".936",".939")]]
for x in poles:nz(W(x))
for z in rem(W*H4*Ls-theta*lb):close(z)
LL=ap(hull(XX))
II=[nz(ap(hull([y for j,y in enumerate(XX)if j!=i])).integral()(1))for i in range(14)]
ww=[z/nz(LL.derivative()(x))for z,x in zip(II,XX)]
for i,x in enumerate(XX):
    if i not in (0,7,8):close(II[i]*mm(x)-theta*lb(x))
for j in range(14):close(dot(ww,[x**j for x in XX])-I/(j+1))
J5=ap([B(x)for x in J[2]])
df=dot(ww,[x**14 for x in XX])-I/15;assert df>0
close(df-bta*(Y*(1-Y)*J5*J5).integral()(1))
print("Fourteen separated live signed sites, eleven genuinely affine cardinal contacts, all original degree-thirteen moments and strict degree-fourteen scalar defect.")
w=ww[:7]
raw=[[h*w[i]*z/nz(w[j])for j,z in enumerate(r)]+[Z]*(6-i)for i,r in enumerate(AA)]
for i,r in enumerate(raw):
    assert all(z==0 for z in r[i+1:])
    for j,T0 in enumerate(T7):close(dot(r,[a*y**j for a,y in zip(w,zt)])/h-w[i]*pe(T0,zt[i])/lv(zt[i]))
    for j,v in enumerate(Vb):
        close(dot(r,[a*y**j*pe(G,y)for a,y in zip(w,zt)])/h-w[i]*pe(G,zt[i])*pe(v,zt[i])/lv(zt[i]))
close(raw[4][4]);close(raw[6][6])
o=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
def oldroot(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return o["root"](p,"1.2512","1.2513",n)
old=FunctionType(o["old_guard"].__code__,{**o["old_guard"].__globals__,"root":oldroot})
assert B("1.2512")<old((1-ff[0])/(1-b),1-b,[*[h*y for y in zt[1:]],*ff[1:]])<B("1.2513")
print("Original 49 scalar/21 marked raw comparisons, both actual zero diagonals, and all moved old 72/200/divisor guards. No eighth or full ordinary claim.")
