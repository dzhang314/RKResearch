#!/usr/bin/env python3
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from types import FunctionType
from math import prod
import runpy,sys
import sympy as S
from flint import arb,arb_mat,arb_poly,ctx
from circuit import evaluate,low,dets,extend,pe,pd,fit,pp,pm,hull,dot,J

R=Path(__file__).resolve().parents[1]
pins={
    "dirk14-diffuse-d2-nonlinear-rank-three-five":"1a5f942193d82d93fcae77aea0e00e01cf2f4b6481ad2940d13d71a3274e4c72",
    "dirk14-null-restore-fourth-delay-eight":"68b41efd622862bbfca81638c0df6e04702331336d33ffb9eba29e70a5663cb2",
    "dirk14-null-restore-fourth-delay":"ebc3fe9d21bed22eb4171212e8adba1f05ac2d73db0ea42e5097b1ac36f0cd8b",
    "dirk14-nine-old-latest-clean-restore":"aa7b8f666b9e1f9e8dedbb52aab77e2d35c5a66c94800c335c5238a91e6eaf3e",
}
for p,h in pins.items():
    P=R/p;m=P/"SHA256SUMS"
    assert sha256(m.read_bytes()).hexdigest()==h
    for l in m.read_text().splitlines():
        a,f=l.split(maxsplit=1);assert sha256((P/f).read_bytes()).hexdigest()==a

# The literal low fifth equations have a square resultant, not a live raw Jacobian.
sys.path.insert(0,str(R/"dirk14-diffuse-d2-nonlinear-rank-three-five"))
from exact_rows import calc,X,Y as bvar
vvar=S.Symbol("v")
r0,u0=S.Rational(2,3),S.Rational(3,4)
q0,qG,qYG,lin,E,*_=calc(r0,u0,vvar,False)
def P(a,v):
    return ((4074381*v*v-7794468*v+3720087)*a**3
            +(-850743*v*v+1524339*v-682344)*a*a
            +(62694*v*v-102762*v+41148)*a-1716*v*v+2368*v-816)
coef=-18611058878891683674587136
factor=coef*X**3*vvar**6*(9*X-1)*(27*X-2)**2*(27*X+16)*(81*X-4)**3
factor*= (vvar-1)**2*(3*vvar-2)**2*(4*vvar-3)**4
assert S.expand(E.as_expr()-factor*P(X,vvar)**2)==0
assert S.cancel(q0+(139968*X*X*bvar-98415*X*X-110592*X*bvar*bvar
                   +161568*X*bvar-1701*X-65536*bvar*bvar+1280*bvar)/(41472*X))==0
E5n,E5d=S.cancel(qG.subs({S.Symbol("d"):lin})).as_numer_denom()
E5d=S.Poly(E5d,X,bvar,vvar)
ctx.dps=245
def B(x):return x if isinstance(x,arb) else arb(str(x))
Z,I=B(0),B(1)
Y=arb_poly([0,1])
def sn(x):
    if x>0:return 1
    if x<0:return -1
    raise AssertionError(("not strict",x))
def nz(x):sn(x);return x
def close(x):
    assert 0 in x and abs(x)<B("1e-26"),x

# Forward interval derivatives of the same finite polynomial/rational circuit.
N=7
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
        b=co(b);d=nz(b.x);z=a.x/d
        return D(z,[(u-z*v)/d for u,v in zip(a.d,b.d)])
    def __rtruediv__(a,b):return co(b)/a
    def __pow__(a,k):
        assert isinstance(k,int) and k>=0
        if not k:return D(I)
        return D(a.x**k,[k*a.x**(k-1)*v for v in a.d])
def co(x):return x if isinstance(x,D) else D(x)
def fn(*v,full=False):
    a,bo,h,b,x,y,c=v
    r,u=(a*0+1)*2/3,(a*0+1)*3/4
    rr,U=evaluate(*v,r,u,extra=True)
    ys,A,T,G,H,S,Q=(U[z]for z in ("ys","A","T","G","H","S","Q2"))
    k,qr,es,C,F6=dets(ys,T,G,[H,S,Q])
    d=pe(es[0],y)/pe(F6,y)/pe(qr[0][0],y)
    ret=[rr[0],P(a,c)/1000,*rr[2:6],d]
    return (ret,rr,U,qr,es,F6)if full else ret
cc=[
"0.1560389242777686671662594262014810906037170160222798638235524535872587733847533430072753",
"0.2019019569394103112952004619825257287787025471276466154625975747990490480727058676714144",
"0.4143953061433041133291649052327511685006818531580028826516185471350386832614019716546899",
"0.3759866647225935277985501141265520804096679044822568115919432225338843075919015241381198",
"1.503160679515117371102889787813388910530451358906559417656828541243227611276740570061636",
"0.1394282313253030157865191189340548125477776423076287653660027788738402890687862262139274",
"1.373709698991344791021905251626212315285219189564679182811989149488776434788208278124316",
]
tol="1e-71"
box=[arb(x,tol)for x in cc]
def jac(xs):return arb_mat([r.d for r in fn(*[D(x,[I if j==i else Z for j in range(N)])for i,x in enumerate(xs)])])
P0=jac(list(map(B,cc))).inv()
C=arb_mat([[P0[i,j].mid()for j in range(N)]for i in range(N)])
assert all(C[i,j].is_exact() for i in range(N)for j in range(N))
nz(C.det())
E=arb_mat([[I if i==j else Z for j in range(N)]for i in range(N)])-C*jac(box)
k=B("1e-24")
assert all(sum((abs(E[i,j])for j in range(N)),Z)<k for i in range(N))
dx=C*arb_mat([[x.x]for x in fn(*map(D,cc))])
assert all(abs(dx[i,0])+k*B(tol)<B(tol)for i in range(N))
a,bo,h,b,t6,t7,v=box;r,u=B("2/3"),B("3/4")
ret,rr,U,qr,es,F6=fn(*box,full=True)
for x in ret:close(x)
qlead=nz(110592*a+65536)
bother=(139968*a*a+161568*a+1280)/qlead-bo
assert B(".15922")<bother<B(".15924") and B(".20189")<bo<B(".20192")
def poly3(p,x,y,z):
    return sum((B(c)*x**i*y**j*z**k for (i,j,k),c in p.terms()),Z)
for bb in (bo,bother):
    nz(poly3(E5d,a,bb,v))
    nz(low(r,u,v,a,bb)[-1])
other=low(r,u,v,a,bother)[0][1]
assert B("-.00050")<other<B("-.00049")
# Thus the exact resultant-zero common fourth/fifth root is the actual b,
# not the other zero of the fourth numerator.
print("Exact square-resultant deflation, live original fifth branches, and seven-variable outward contraction with true zero self.")

ys,A,T,G,H,S0,Q=(U[z]for z in ("ys","A","T","G","H","S","Q2"))
rn=[rr for _,rr in qr]
top=nz(rn[0][5]);rho=rn[1][5]/top;nz(pe(F6,rho))
e=[j-rho*i for i,j in zip(rn[0],rn[1])]
close(e[5]);e=e[:5]
ye=[Z]+e
for x,y,z0 in zip(rn[2],rn[1],ye):close(x-rho*y-z0)
Jp=lambda p:[Z]+[v/(j+1)for j,v in enumerate(p)]
eU=fit([pe(Jp(e),x)/nz(pe(G,x))for x in ys[1:]],ys[1:])
for t in eU[3:]:close(t)
eU=eU[:3]
ce=pe(eU,rho);ell=[eU[1]+rho*eU[2],eU[2]]
nz(1+ell[1]);de=(t7-rho)*pe(G,t7)-pe(e,t7);nz(de)
for x,y0 in zip(Jp(e),[p+ce*q for p,q in zip(pp(ell,e),rn[0])]):close(x-y0)
for x in rr:close(x)
assert B("1.50315")<t6<B("1.50317") and B(".13942")<t7<B(".13944")
assert B("-.01160")<pe(G,t6)<B("-.01158") and B(".00724")<pe(G,t7)<B(".00726")
assert abs(pe(G,ys[2])/ys[2]-I/6)>B(".067")
print("Exact primitive transfer controls the third true marked action; all resonance, new-height and zero-self pivots live.")

# Joint scalar reconstruction: the two tail sites fix an affine inverse
# interpolation and hence all seven unassigned proper sites.
m,FF=map(arb_poly,(U["m"],U["F"]))
alpha,beta=U["alpha"],U["beta"]
assert beta>B(".0500")
p=h*t6;q=h*t7
HH=arb_poly(hull([h*y for y in ys[1:5]]))
mom=lambda k:I/((k+2)*(k+3))
W=arb_poly([sum((FF[k]*mom(k-1-j)for k in range(j+1,8)),Z)for j in range(7)])
def red(p):
    f=[p[i]for i in range(max(p.degree()+1,6))]
    for j in range(len(f)-1,5,-1):
        v=f[j]
        for i in range(6):f[j-6+i]-=v*m[i]
    return f[:6]
cols=[red(Y**j*W*HH)for j in range(6)]
M=arb_mat([[c[i]for c in cols]for i in range(6)]);nz(M.det())
L=M.inv()*arb_mat([[I],[Z],[Z],[Z],[Z],[Z]])
E0=arb_poly([L[i,0]for i in range(6)])
for x in red(W*HH*E0-1):close(x)
s1,s2=E0(p)/nz(m(p)),E0(q)/nz(m(q))
k=nz((s2-s1)/nz(q-p));l=s1-k*p
theta=nz(-I/k)
assert B("9.98e-14")<theta<B("1.001e-13")
F7=(E0-(l+k*Y)*m)*(-I/k)
close(F7(p));close(F7(q))
def root(P,l,r,want=F("1e-44")):
    l,r=F(l),F(r)
    sg=sn(P(B(l)));assert sn(P(B(r)))==-sg
    while r-l>want:
        t=(l+r)/2;v=P(B(t))
        if 0 in v:assert r-l<F("1e-38");break
        if sn(v)==sg:l=t
        else:r=t
    z=arb(str((l+r)/2),str((r-l)/2));nz(P.derivative()(z))
    return z
ff=[root(F7,l,r)for l,r in [(".06440",".06442"),(".20026",".20031"),
       (".58796",".58801"),(".80389",".80393"),(".93785",".93791")]]
for u0 in [p,q,*ff]:nz(F7.derivative()(u0));nz(m(u0))
xx=[*[h*y for y in ys],q,I,b,*ff];assert len(xx)==14
for j,x in enumerate(xx):
    for y in xx[:j]:assert abs(x-y)>B(".0066")
# The six off-site m roots are real simple, distinct from the true scalar sites.
poles=[root(m,l,r)for l,r in [(".06241",".06246"),(".19772",".19778"),(".52128",".52136"),
        (".63517",".63524"),(".80395",".80402"),(".93786",".93791")]]
for x in poles:nz(W(x))
nz(m(b));nz(FF.derivative()(b))
hullall=arb_poly(hull(xx))
hullp=HH*F7
for u0 in red(W*hullp-theta):close(u0)
for j,x in enumerate(xx):
    if j not in (0,7,8):nz(m(x))
II=[nz(arb_poly(hull([y for j,y in enumerate(xx)if j!=i])).integral()(I))for i in range(14)]
w=[x/nz(hullall.derivative()(y))for x,y in zip(II,xx)]
for i,x in enumerate(xx):
    if i not in (0,7,8):close(II[i]*m(x)-theta)
for j in range(14):close(dot(w,[x**j for x in xx])-I/(j+1))
J5=arb_poly([B(x)for x in J[2]])
dn=(Y*(1-Y)*J5*J5).integral()(I);assert dn>0
df=dot(w,[x**14 for x in xx])-I/15;assert df>0;close(df-beta*dn)
print("Exact inverse affine scalar hull, fourteen separated live signed weights, all degree-thirteen moments, eleven original contacts and strict next scalar defect.")

rr7,ys,A,T,*_=extend(ys,A,T,G,[H,S0,Q],t7)
# Independent original raw comparison of every current action, including
# the third marked output neither imposed in fn nor used to solve the row.
w7=w[:7]
raw=[[h*w7[i]*x/nz(w7[j])for j,x in enumerate(row)]+[Z]*(6-i)for i,row in enumerate(A)]
assert all(x==0 for i,row in enumerate(raw)for x in row[i+1:])
close(raw[-1][-1])
for j,f in enumerate(T):
    for i,row in enumerate(raw):
        close(dot(row,[a*x**j for a,x in zip(w7,ys)])/h-w7[i]*pe(f,ys[i]))
for j,f in enumerate((H,S0,Q)):
    for i,row in enumerate(raw):
        close(dot(row,[a*pe(G,x)*x**j for a,x in zip(w7,ys)])/h-w7[i]*pe(G,ys[i])*pe(f,ys[i]))
print("Seven literal physical reverse rows: all 49 scalar and 21 marked original comparisons, actual zero self.")

xp=ff[0];s=1-b;oldA=(1-xp)/s
o=runpy.run_path(str(R/"dirk14-null-restore-fourth-delay-eight"/"replay.py"))
def oldroot(f,l,r,n):
    assert (l,r)==("1.54","1.555")
    return o["root"](f,"1.2487","1.2488",n)
old=FunctionType(o["old_guard"].__code__,{**o["old_guard"].__globals__,"root":oldroot})
zz=old(oldA,s,[*[h*x for x in ys[1:]],*ff[1:]])
assert B("1.2487")<zz<B("1.2488")
print("Moved old 72 literal/200 rooted guards and all eligible restore divisors pass. No eighth, actual future restore or full ordinary order.")
