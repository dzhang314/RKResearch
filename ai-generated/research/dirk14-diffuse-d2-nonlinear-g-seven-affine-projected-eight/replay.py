#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy,sys
from flint import arb,arb_mat,arb_poly,ctx
R=Path(__file__).resolve().parents[1]
P=R/"dirk14-diffuse-d2-nonlinear-g-seven-zero-self-seven"
ms=P/"SHA256SUMS"
assert sha256(ms.read_bytes()).hexdigest()=="19abb123d6b18604e9751c0fbd799cc0b44f12c50df001347f70929d3b4c08ba"
for l in ms.read_text().splitlines():
    h,f=l.split(maxsplit=1);assert sha256((P/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
with redirect_stdout(StringIO()) as f: V=runpy.run_path(str(P/"replay.py"))
assert f.getvalue()==(P/"expected.txt").read_text()
from circuit import low,pe,pd,fit,hull,pm,pai,psub,pp,dot,rsump,row,J
from row_circuit import jp,model
B,Z,I,X,nz,close,root=(V[k]for k in ("B","Z","I","Y","nz","close","root"))
ctx.dps=295
N=8
class D:
    def __init__(self,x,d=None):self.x=B(x);self.d=[Z]*N if d is None else d
    def __neg__(a):return D(-a.x,[-d for d in a.d])
    def __add__(a,b):
        b=co(b);return D(a.x+b.x,[u+v for u,v in zip(a.d,b.d)])
    __radd__=__add__
    def __sub__(a,b):return a+-co(b)
    def __rsub__(a,b):return co(b)+-a
    def __mul__(a,b):
        b=co(b);return D(a.x*b.x,[u*b.x+a.x*v for u,v in zip(a.d,b.d)])
    __rmul__=__mul__
    def __truediv__(a,b):
        b=co(b);q=nz(b.x);z=a.x/q
        return D(z,[(u-z*v)/q for u,v in zip(a.d,b.d)])
    def __rtruediv__(a,b):return co(b)/a
    def __pow__(a,k):
        assert isinstance(k,int) and k>=0
        if not k:return D(I)
        return D(a.x**k,[k*a.x**(k-1)*v for v in a.d])
def co(x):return x if isinstance(x,D) else D(x)

cs=[
"0.160525725096236216672855324030245188952779812337834204990340636426603662910743982892577397072885852786887004484121616553762559",
"0.207638194464893532340524919638682637814779976024065891383869080667631359423172664399950462429548106006000910332393327232054118",
"0.419140896571728875303313817050433270995220122396535368640653484926498719984792262064837185617388403104421148574338075482652861",
"0.388615345073351995750776792446873567707623427510477619122360958801283812388298716084755787617062471122365033146324967471949971",
"2.24355532781433306993247676286970531578302273349171826714940293749350280054115909690949054371843406137652554107479856085749471",
"1.84516963767105410540223447238558527389803245755137193614231787660254642606540032580759991182977338773613981247137542455624818",
"1.35014923364205937741112126649769607718011986639965009047533429596079642103180562214805921753580653684075064156834648666785603",
"0.959959015477862695628895904168705895433451615735652906322597576695539394717402357548630801664455875780597977501666157161004928",
]
rad="1e-90";box=[arb(x,rad)for x in cs]
def jac(xs):
    return arb_mat([a.d for a in model(*[D(x,[I if j==i else Z for j in range(N)])
                                      for i,x in enumerate(xs)])])
M=jac(list(map(B,cs))).inv()
P0=arb_mat([[M[i,j].mid()for j in range(N)]for i in range(N)])
assert all(P0[i,j].is_exact()for i in range(N)for j in range(N))
nz(P0.det())
Q=arb_mat([[I if i==j else Z for j in range(N)]for i in range(N)])-P0*jac(box)
k=B("1e-30")
assert all(sum((abs(Q[i,j])for j in range(N)),Z)<k for i in range(N))
cx=P0*arb_mat([[a.x]for a in model(*map(D,cs))])
assert all(abs(cx[i,0])+B(rad)*k<B(rad)for i in range(N))
a,b0,h,b,t6,t7,v,x8=box
ret,U=model(*box,full=True)
for t in [*ret,*U["es"],*U["rem"],*U["rA"],*U["rE"]]:close(t)
for t in [U["p5"],U["pj"],U["p6"],U["psig"],U["p8"],U["P5"][4],*U["piv"]]:nz(t)
assert B("1.35014")<v<B("1.35016") and B("2.24354")<t6<B("2.24357")
assert B("1.84515")<t7<B("1.84519") and B(".95994")<x8<B(".95998")
assert B("-7.59")<U["p8"]<B("-7.57")
lg=fit(U["lowG"][:4],U["lowY"][:4])
el=psub(U["H"],rsump([pm(q,c)for q,c in zip(U["ps"],lg)]))
nz(pe(el,v));nz(1+el[1])
for w in psub(jp(lg),pai(pp(el,lg),pm(hull(U["lowY"][:4]),lg[3]*(I/4-el[1])))):close(w)
e=psub(U["r1"],pm(U["r0"],U["rho"]));close(e[-1]);e=e[:5]
F6=U["F6"]
nz(U["a5"]);nz(pe(F6,U["rho"]))
ee=fit([pe(jp(e),y)/nz(pe(U["G"],y))for y in U["Y"][1:]],U["Y"][1:])
for w in ee[3:]:close(w)
ee=ee[:3];c=pe(ee,U["rho"]);ell=[ee[1]+U["rho"]*ee[2],ee[2]]
for w in psub(jp(e),pai(pp(ell,e),pm(U["r0"],c))):close(w)
nz(1+ell[1]);nz(U["et"]);nz(U["qt"]);nz(pe(F6,t7))
for w in U["AB"]:close(pe(w,t7))
print("Rigorous eight-variable common real point on the alternate separated sixth/seventh sheet, exact fifth/seventh primitive guards and live two-mark pivot.")

Y7=U["Y7"];G=U["G"];la=U["la"];lv=lambda y:nz(pe(la,y))
sg=U["sig"];assert B("-.75978")<sg<B("-.75976")
sf=U["Theta"];assert B("-1.66e-12")<sf<B("-1.65e-12")
m,FF,W,H4,Ls=map(arb_poly,(U["m"],U["F"],U["W"],U["H4"],U["L"]))
assert U["be"]>B(".0577")
nz(m(b));nz(FF.derivative()(b));nz(m(h))
ff=[root(Ls,lo,hi,F("1e-53"))for lo,hi in [(".06368",".06372"),(".20549",".20553"),
              (".59558",".59563"),(".81873",".81879")]]
for x in [U["x6"],U["x7"],x8,*ff]:close(Ls(x));nz(Ls.derivative()(x))
Xall=[*[h*y for y in Y7],x8,I,b,*ff];assert len(Xall)==14
for j,x in enumerate(Xall):
    assert abs(lv(x/h))>B(".025")
    for y in Xall[:j]:assert abs(x-y)>B(".019")
poles=[root(m,lo,hi,F("1e-53"))for lo,hi in [(".059",".069"),(".195",".215"),
    (".518",".548"),(".590",".642"),(".784",".812"),(".923",".944")]]
for x in poles:nz(W(x))
for i,x in enumerate(Xall):
    if i not in (0,8,9):nz(m(x))
hullall=arb_poly(hull(Xall))
phi=H4*Ls
def rem(p):
    ss=[p[i]for i in range(max(p.degree()+1,6))]
    for j in range(len(ss)-1,5,-1):
        q=ss[j]
        for i in range(6):ss[j-6+i]-=q*m[i]
    return ss[:6]
for t in rem(W*phi-sf*(1+(sg/h)*X)):close(t)
II=[nz(arb_poly(hull([z for j,z in enumerate(Xall)if i!=j])).integral()(1))
    for i in range(14)]
ww=[z/nz(hullall.derivative()(y))for z,y in zip(II,Xall)]
for j,x in enumerate(Xall):
    if j not in (0,8,9):close(II[j]*m(x)-sf*lv(x/h))
for j in range(14):close(dot(ww,[x**j for x in Xall])-I/(j+1))
J5=arb_poly([B(x)for x in J[2]])
defect=dot(ww,[x**14 for x in Xall])-I/15;assert defect>0
close(defect-U["be"]*(X*(1-X)*J5*J5).integral()(1))
print("Fourteen individually live signed weights, strict gaps, eleven original affine contacts, all degree-thirteen scalar moments and strict next scalar defect.")

TB,VB=(U[n]for n in ("TB","VB"))
CB=lambda p:rsump([pm(T0,z)for T0,z in zip(TB,p)])
A6=U["A"]
T6tau=-pe(CB(F6[:-1]),t7)/lv(t7)
T6b=fit([lv(y)*(f-y**7/7)/nz(pe(G,y))for y,f in zip(Y7[1:],
    [dot(row0,[x**6 for x in Y7[:i+1]])for i,row0 in enumerate(A6)if i]+[T6tau])],Y7[1:])
P6bar=pai([Z]*7+pm(la,I/7),pp(G,T6b))
A7=[*A6,row([pe(p,t7)/lv(t7)for p in [*TB,P6bar]],Y7)]
close(A7[6][6])
y=x8/h
d=nz(U["D"]/lv(y))
p=nz(pe(F6,y)*((y-t7)*U["ell"]-U["D"])/nz(pe(F6,t7)*lv(y)))
L8=pe(U["F7"],y)*U["ell"]/lv(y)
T6new=L8-pe(CB(F6[:-1]),y)/lv(y)
base=[pe(T0,y)/lv(y)-p*t7**j-d*y**j for j,T0 in enumerate(TB)]
A8=[*A7,[*row(base,Y7[:6]),p,d]]
Y8=[*Y7,y]
w8=ww[:8]
raw=[[h*w8[i]*c/nz(w8[j])for j,c in enumerate(r)]+[Z]*(7-i)for i,r in enumerate(A8)]
for i,r in enumerate(raw):
    assert all(c==0 for c in r[i+1:])
    for j,T0 in enumerate([*TB,P6bar]):
        t=T6new if (i,j)==(7,6) else pe(T0,Y8[i])/lv(Y8[i])
        close(dot(r,[a*z**j for a,z in zip(w8,Y8)])/h-w8[i]*t)
    for j,V0 in enumerate(VB):
        close(dot(r,[a*z**j*pe(G,z)for a,z in zip(w8,Y8)])/h-w8[i]*pe(G,Y8[i])*pe(V0,Y8[i])/lv(Y8[i]))
close(raw[4][4]);close(raw[6][6])
print("All 56 literal scalar and 24 original marked comparisons on eight actual chronological raw rows; true eighth self and seventh tap are live.")

xa=ff[0]
F3=(X-I)*(X-b)*(X-xa)
F0=F3**2
Uold=[F0.derivative(),X*F0.derivative(),F0]
D6=[w*(pe(P6bar,z/h)/lv(z/h)-(z/h)**7/7)for z,w in zip(Xall,ww)]
late=range(14)
keep=[i for i in late if i not in (8,9)]
for p0 in Uold:close(sum((D6[i]*p0(Xall[i])for i in keep),Z))
dd=nz(w8[7]*(T6new-pe(P6bar,y)/lv(y)))
M=arb_mat([[p0(z)for z in ff[1:]]for p0 in Uold])
nz(M.det())
rr=M.inv()*arb_mat([[-dd*p0(x8)]for p0 in Uold])
D6[7]+=dd
for k in range(3):D6[11+k]+=rr[k,0]
for p0 in Uold:close(sum((D6[i]*p0(Xall[i])for i in keep),Z))
o=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
def oldroot(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return o["root"](p,"1.2639","1.2641",n)
old=FunctionType(o["old_guard"].__code__,{**o["old_guard"].__globals__,"root":oldroot})
zz=old((1-xa)/(1-b),1-b,[*[h*t for t in Y7[1:]],x8,*ff[1:]])
assert B("1.2639")<zz<B("1.2641")
print("The actual changed D6 value extends to all projected U′ tests without altering earlier outputs; old 72/200 and restore-divisor guards passed.")
print("No ninth, actual forward restore, other full high old transfers, or ordinary order-fourteen assertion.")
