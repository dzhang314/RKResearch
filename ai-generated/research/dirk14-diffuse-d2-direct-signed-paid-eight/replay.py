#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from itertools import permutations
from pathlib import Path
from types import FunctionType
import runpy,sys
from flint import arb_mat,arb_poly,ctx

R=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).resolve().parents[1]
D=R/"dirk14-diffuse-d2-degree-eight-resonant-scalar-seven"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="685aaeade366a6f898a5c5f57e365aa664e5852d318eb856a557e00ed8a28cc5"
for l in M.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as buf:
    U=runpy.run_path(str(D/"replay.py"))
assert buf.getvalue()==(D/"expected.txt").read_text()
ctx.dps=355
B,I,Z,X,root,nz,sn,hull,dot,ap,wb,mom,wm=[U[n]for n in
    ("B","I","Z","Y","root","nz","sn","hull","dot","ap","wb","mom","wm")]
V=U["v"]
y6,g6=U["ys"],U["gs"]
Y=arb_poly([0,1])
tau,y=B("-86/25"),B("21/10")
for j,z in enumerate([*y6,tau,y]):
    for t in [*y6,tau,y][:j]:
        nz(z-t)
gt=nz(U["Je"](tau)/nz(U["Ue"](tau)))
dt=gt*U["U2"](tau)-U["J2"](tau)
L5=U["L5"]
s=dt/nz(gt*U["q4"]*L5(tau)-tau*dt)
assert B("-.75540")<s<B("-.75537")
lam=lambda t:nz(1+s*t)
Ys=[*y6,tau,y]
for t in Ys:lam(t)
H,S,Q2=[U[n]for n in ("H","S","Q2")]
Qv=lambda t:[H(t),S(t),Q2(t)-s*U["q4"]*L5(t)/lam(t)]
r=[V["fit"](U["ys0"],[g*(t**j if j else V["K"].one)
                for g,t in zip(U["gs0"],U["ys0"])])for j in range(3)]
rv,jr,pv=[list(map(ap,ls))for ls in (r,[t.integrate()for t in r],[V["P"](t)for t in r])]
def small(t):assert 0 in t and abs(t)<B("1e-30"),t
f1=[q-p(y)for q,p in zip(Qv(y),pv)]
# Three exact physical columns, with the receiver height as indeterminate.
E=[[arb_poly([tau**j*gt-rv[j](tau)]),arb_poly([-rv[j](y),y**j]),arb_poly([-jr[j](y),f1[j]])]
   for j in range(3)]
def determinant(A):
    n=len(A);D=arb_poly()
    for p in permutations(range(n)):
        c=arb_poly([(-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))])
        for i,j in enumerate(p):c*=A[i][j]
        D+=c
    return D
q=determinant(E)
assert q.degree()==2
nz(q[2])
g=nz(root(q,"-.005145","-.005143",Q("1e-120")))
assert B("-.005145")<g<B("-.005143")
C=[[p(g)for p in a]for a in E]
mat=arb_mat([a[:2]for a in C[:2]])
assert B("-2398")<mat.det()<B("-2397")
p,d=list(mat.solve(arb_mat([[a[2]]for a in C[:2]])))
nz(p);nz(d)
for a in C:small(a[2]-dot(a[:2],[p,d]))
print("Actual seventh and eighth marked gates: live simple height quadratic, original two-tap pivot, three true eighth equations.")

# Exact monic Jacobi polynomial for X(1-X), not an approximate catalog.
mu=lambda j:Q(1,(j+2)*(j+3))
c=[[mu(i+j) for j in range(6)]+[-mu(i+6)]for i in range(6)]
for j in range(6):
    z=c[j][j]
    assert z
    c[j]=[u/z for u in c[j]]
    for i in range(6):
        if i!=j:c[i]=[x-c[i][j]*v for x,v in zip(c[i],c[j])]
j6=[row[-1]for row in c]+[Q(1)]
assert all(sum(z*mu(i+j)for j,z in enumerate(j6))==0 for i in range(6))
j6=list(map(B,j6))
gs=[*g6,gt,g]
py=Ys[1:];pg=gs[1:]
H7y=hull(py);phi=H7y.derivative()
cw=[z*lam(z)/(nz(h)*nz(phi(z)))for z,h in zip(py,pg)]
eq=arb_poly([j6[j]*dot(cw,[z**j for z in py])for j in range(7)])
assert eq.degree()==6
nz(eq[6])
eta=nz(root(eq,".0968928",".0968929",Q("1e-100")))
nodes=[eta*z for z in Ys]
xp=nodes[1:]
H7=hull(xp)
pols=[hull(xp[:i]+xp[i+1:]) for i in range(7)]
mat=arb_mat([[wm(t*X**j)for j in range(7)]for t in pols])
nz(mat.det())
a=list(mat.solve(arb_mat([[-x*lam(z)/nz(h)]for x,z,h in zip(xp,py,pg)])))
small(a[6])
# The exact leading-coefficient relation is paid by eq(eta)=0.
T=arb_poly(a[:6]);K=I/nz(T[5]);nz(K)
assert B("3.90e-10")<K<B("3.92e-10")
fu=[root(T,l,r,Q("1e-65"))for l,r in [
    (".03235",".03236"),(".39280",".39281"),(".60243",".60245"),(".79455",".79456"),(".93541",".93543")]]
assert all(0 in T(q)for q in fu)
print("Degree-six dilation, exact positive Gram lowering, and all five distinct simple real scalar attachment roots.")

Xall=[*nodes,I,*fu]
assert len(Xall)==14
for j,x in enumerate(Xall):
    lam(x/eta)
    for t in Xall[:j]:assert abs(x-t)>B(".008"),(x,t)
om=hull(Xall)
for i,co in enumerate((om+X*(1-X)*H7*T*K).coeffs()):small(co)
Ii=[nz(mom(hull(Xall[:j]+Xall[j+1:])))for j in range(14)]
w=[v/nz(om.derivative()(x))for v,x in zip(Ii,Xall)]
assert all(abs(t)>B("4.8e-8")for t in w)
GG=[Z]+[nz(K*x*lam(x/eta)/a)if j!=8 and j!=10 else Z
        for j,(x,a) in enumerate(zip(Xall,Ii))if j]
for i in range(1,8):small(GG[i]-gs[i])
for i,x in enumerate(Xall):
    if i not in (0,8,10):small(Ii[i]*GG[i]-K*x*lam(x/eta))
for j in range(14):small(dot(w,[x**j for x in Xall])-I/(j+1))
df=nz(dot(w,[x**14 for x in Xall])-I/15)
small(df-K*wm(H7*T))
print("All fourteen original scalar moments and eleven affine cardinal height identities; strict next scalar defect.")
def solve(C,f):
    a=arb_mat(C);nz(a.det())
    return list(a.solve(arb_mat([[x]for x in f])))
A=[[wb(x)for x in row]for row in V["A"][:6]]
P=list(map(ap,V["ps"]))
base=[[t**j for t in y6]for j in range(6)]
target=lambda t,k:[t**(j+1)/(j+1)+k*P[j](t)for j in range(6)]
A.append(solve(base,target(tau,gt))+[Z])
A.append(solve(base,[u-p*tau**j-d*y**j for j,u in enumerate(target(y,g))])+[p,d])
T6=arb_poly.interpolate(Ys[1:7],[lam(Ys[i])*(dot(A[i],[t**6 for t in Ys[:i+1]])-Ys[i]**7/7)/nz(gs[i])
                                   for i in range(1,7)])
# Independent polynomial action on the hull for eighth's released degree six.
r6=Y**6-U["F6"]
Z6=r6.integral()(y)+g*sum(r6[j]*a(y)for j,a in enumerate(P))+p*U["F6"](tau)+d*U["F6"](y)
raw=[[eta*w[i]*a/nz(w[j])for j,a in enumerate(r)]+[Z]*(7-i)for i,r in enumerate(A)]
for i,t in enumerate(Ys):
    W=raw[i]
    assert all(a==0 for a in W[i+1:])
    for j,v in enumerate(target(t,gs[i])):
        small(dot(W,[a*z**j for a,z in zip(w[:8],Ys)])/eta-w[i]*v)
    v=Z6 if i==7 else t**7/7+gs[i]*T6(t)/lam(t)
    small(dot(W,[a*z**6 for a,z in zip(w[:8],Ys)])/eta-w[i]*v)
    for j,q in enumerate(Qv(t)):
        small(dot(W,[a*k*z**j for a,k,z in zip(w[:8],gs,Ys)])/eta-w[i]*gs[i]*q)
assert raw[6][6]==0
nz(raw[7][6]);nz(raw[7][7])
print("All 56 literal scalar and 24 original marked comparisons on eight actual signed reverse rows; live eighth self and seventh tap.")
b,aa=fu[1],fu[0];scale=I-b
assert B("1.5935")<(I-aa)/scale<B("1.5938")
old0=U["o"]
def oldroot(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return root(p,"1.2930","1.2932",Q(1,10**n))
old=FunctionType(old0["old_guard"].__code__,{**old0["old_guard"].__globals__,"root":oldroot})
assert B("1.2930")<old((I-aa)/scale,scale,[*nodes[1:],*fu[2:]])<B("1.2932")
print("Same-point old model 72 component and 200 rooted comparisons and every eligible restore divisor.")
assert B("7.407e-9")<df<B("7.409e-9")
assert B("-6.623")<Z6-y**7/7-g*T6(y)/lam(y)<B("-6.622")
print("Strict size-fifteen scalar defect and nonzero actual sixth-degree release at eighth.")
print("No ninth, completed physical restoration, or full order-fourteen result.")
