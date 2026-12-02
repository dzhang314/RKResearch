#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from itertools import permutations
from pathlib import Path
from types import FunctionType,SimpleNamespace
import runpy
from flint import arb,arb_mat,arb_poly,ctx
D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-paid-eight"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="39ac3637edc430c004edf63a02e204a5d36da981a47b441ede0a0fab92bc6145"
for l in M.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as buf:
    A=runpy.run_path(str(D/"replay.py"))
assert buf.getvalue()==(D/"expected.txt").read_text()
ctx.dps=355
U=A["U"];V=A["V"]
B,I,Z,X,Y,root,nz,sn,hull,dot,mom,wm,ap,wb,determinant,solve=[A[n]for n in
 ("B","I","Z","X","Y","root","nz","sn","hull","dot","mom","wm","ap","wb","determinant","solve")]
y6,g6=A["y6"],A["g6"]
rv,jr,pv=[A[x]for x in ("rv","jr","pv")]
H,S,Q2,L5=[A[x]for x in ("H","S","Q2","L5")]
tau=B("63/10")
gt=nz(U["Je"](tau)/nz(U["Ue"](tau)))
dt=gt*U["U2"](tau)-U["J2"](tau)
s=dt/nz(gt*U["q4"]*L5(tau)-tau*dt)
assert B("-.84156")<s<B("-.84153")
lam=lambda t:nz(1+s*t)
Qv=lambda t:[H(t),S(t),Q2(t)-s*U["q4"]*L5(t)/lam(t)]
J6=arb_poly(A["j6"])
Kb=(-1)*(1-X)*J6*(I/7)
def hpoly(y):
    f=[q-p(y)for q,p in zip(Qv(y),pv)]
    E=[[arb_poly([tau**j*gt-rv[j](tau)]),arb_poly([-rv[j](y),y**j]),arb_poly([-jr[j](y),f[j]])]
       for j in range(3)]
    p=determinant(E);nz(p[2])
    return p,E
def dpoly(y,g):
    Ys=[*y6,tau,y];gs=[*g6,gt,g]
    p,gg=Ys[1:],gs[1:]
    H=hull(p).derivative()
    w=[z*lam(z)/(nz(k)*nz(H(z)))for z,k in zip(p,gg)]
    eq=arb_poly([J6[j]*dot(w,[z**j for z in p])for j in range(7)])
    nz(eq[6])
    return eq,Ys,gs
def shadow(e,ys,gs):
    x=[e*t for t in ys]
    ps=x[1:]
    gg=gs[1:]
    pols=[hull(ps[:i]+ps[i+1:])for i in range(7)]
    T=solve([[wm(p*X**j)for j in range(7)]for p in pols],
          [-xi*lam(y)/nz(h)for xi,y,h in zip(ps,ys[1:],gg)])
    nz(T[5])
    return arb_poly(T[:6]),T[6],x,hull(ps)
def ori(b,a):
    F=((X-1)*(X-b)*(X-a))**2
    JF=F.integral()
    return Kb(b)*(JF(a)-JF(I))-Kb(a)*(JF(b)-JF(I))
ktub=("-1.79","-1.66")
etub=(".14591",".14607")
atub=(".06857",".06861")
btub=(".59074",".59097")
def point(y):
    q,E=hpoly(y)
    g=root(q,*ktub,Q("1e-118"))
    w,Ys,gs=dpoly(y,g)
    eta=root(w,*etub,Q("1e-105"))
    T,sur,xx,H7=shadow(eta,Ys,gs)
    a=root(T,*atub,Q("1e-78"));b=root(T,*btub,Q("1e-78"))
    return SimpleNamespace(g=g,eta=eta,a=a,b=b,ori=ori(b,a),S=T,Ys=Ys,gs=gs,E=E,x=xx,H7=H7,sur=sur)

ce=Q("2.2051237060026712235395474073181629884086024436813837520781769747")
eps=Q("1e-61")
lo,hi=ce-eps,ce+eps
assert sn(point(B(lo)).ori)*sn(point(B(hi)).ori)==-1
pc=point(B(ce))
def lift(pol,c,eps,l,r):
    e=c+arb(0,B(eps).upper())
    assert B(l)<e.lower() and e.upper()<B(r)
    assert sn(pol(e.lower()))*sn(pol(e.upper()))==-1,(l,r,e,pol(e.lower()),pol(e.upper()))
    nz(pol.derivative()(e))
    return e
y=B(lo).union(B(hi))
q,E=hpoly(y)
g=lift(q,pc.g,"1e-54",*ktub)
wp,Ys,gs=dpoly(y,g)
eta=lift(wp,pc.eta,"1e-46",*etub)
T,sur,nodes,H7=shadow(eta,Ys,gs)
a=lift(T,pc.a,"1e-26",*atub)
b=lift(T,pc.b,"1e-26",*btub)
def small(t):assert 0 in t and abs(t)<B("1e-12"),t
small(sur);small(ori(b,a))
print("Strict old Jacobi orientation crossing with four common simple real root branches.")
K=I/nz(T[5])
ft=[(".38270",".38275"),(".784865",".784905"),(".93130",".93135")]
ff=[lift(T,root(pc.S,l,r,Q("1e-75")),"1e-26",l,r)for l,r in ft]
Xall=[*nodes,I,b,a,*ff]
assert len(Xall)==14
for j,x in enumerate(Xall):
    lam(x/eta)
    for t in Xall[:j]:assert abs(x-t)>B(".011"),(x,t)
om=hull(Xall)
for r in (om+X*(1-X)*H7*T*K).coeffs():small(r)
Ii=[nz(mom(hull(Xall[:j]+Xall[j+1:])))for j in range(14)]
w=[z/nz(om.derivative()(x))for z,x in zip(Ii,Xall)]
assert all(abs(z)>B("1e-8")for z in w)
GG=[Z]+[nz(K*x*lam(x/eta)/a0)if j not in (8,9)else Z for j,(x,a0)in enumerate(zip(Xall,Ii))if j]
for i in range(1,8):small(GG[i]-gs[i])
for i,x in enumerate(Xall):
    if i not in (0,8,9):small(Ii[i]*GG[i]-K*x*lam(x/eta))
for j in range(14):small(dot(w,[x**j for x in Xall])-I/(j+1))
df=nz(dot(w,[x**14 for x in Xall])-I/15)
small(df-K*wm(H7*T))
print("Actual signed scalar rule and eleven cofactor contacts at separated oriented geometry.")
M=[[p(g)for p in k]for k in E]
p,d=solve([r[:2]for r in M[:2]],[r[2]for r in M[:2]])
nz(p);nz(d)
for r in M:small(dot(r[:2],[p,d])-r[2])
A6=[[wb(t)for t in row]for row in V["A"][:6]]
P=list(map(ap,V["ps"]))
base=[[t**j for t in y6]for j in range(6)]
target=lambda t,k:[t**(j+1)/(j+1)+k*P[j](t)for j in range(6)]
A6.append(solve(base,target(tau,gt))+[Z])
A6.append(solve(base,[v-p*tau**j-d*y**j for j,v in enumerate(target(y,g))])+[p,d])
T6=arb_poly.interpolate(Ys[1:7],[lam(Ys[i])*(dot(A6[i],[t**6 for t in Ys[:i+1]])-Ys[i]**7/7)/nz(gs[i])
                                    for i in range(1,7)])
r6=Y**6-U["F6"]
out6=lambda t,k,pd,zp:r6.integral()(t)+k*sum(r6[j]*a0(t)for j,a0 in enumerate(P))+dot(pd,[U["F6"](v)for v in zp])
Z6=out6(y,g,[p,d],[tau,y])
raw=[[eta*w[i]*v/nz(w[j])for j,v in enumerate(row)]+[Z]*(7-i)for i,row in enumerate(A6)]
for i,t in enumerate(Ys):
    rr=raw[i]
    assert all(u==0 for u in rr[i+1:])
    for j,m in enumerate(target(t,gs[i])):
        small(dot(rr,[v*z**j for v,z in zip(w[:8],Ys)])/eta-w[i]*m)
    v=Z6 if i==7 else t**7/7+gs[i]*T6(t)/lam(t)
    small(dot(rr,[v*z**6 for v,z in zip(w[:8],Ys)])/eta-w[i]*v)
    for j,q0 in enumerate(Qv(t)):
        small(dot(rr,[v*k*z**j for v,k,z in zip(w[:8],gs,Ys)])/eta-w[i]*gs[i]*q0)
assert raw[6][6]==0
nz(raw[7][6]);nz(raw[7][7])
print("All 56 literal scalar and 24 marked raw checks; actual late self and tap live.")
o=U["o"]
def oldroot(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return root(p,"1.5895","1.5897",Q("1e-20"))
old=FunctionType(o["old_guard"].__code__,{**o["old_guard"].__globals__,"root":oldroot})
sc=nz(I-b)
assert B("1.5895")<old((I-a)/sc,sc,[*nodes[1:],*ff])<B("1.5897")
print("Same-point literal old model properties and all eligible restore divisors.")
mu=A["mu"]
def mj(n):
    m=[[mu(i+j)for j in range(n)]+[-mu(i+n)]for i in range(n)]
    for k in range(n):
        d=m[k][k];m[k]=[t/d for t in m[k]]
        for j in range(n):
            if j!=k:m[j]=[u-m[j][k]*v for u,v in zip(m[j],m[k])]
    c=[r[-1]for r in m]+[Q(1)]
    assert all(sum(v*mu(i+j)for i,v in enumerate(c))==0 for j in range(n))
    return arb_poly(list(map(B,c)))
J5=mj(5)
dbg=nz(J6(b));del56=nz(J5(a)*J6(b)-J5(b)*J6(a))
assert B("1.832e-9")<df<B("1.834e-9")
assert B("7.68e-8")<del56<B("7.69e-8")
assert B("-3.89e-5")<dbg<B("-3.88e-5")
J7=mj(7)
c5,c6=solve([[J5(x),J6(x)]for x in (a,b)],[-J7(x)for x in (a,b)])
pp,pr=U["divmon"](J7+c6*J6+c5*J5,(X-a)*(X-b))
pp*=X
for t in pr:small(t)
F=((X-1)*(X-b)*(X-a))**2
small(mom(pp.integral()*F))
print("Live Jacobi rank guards, exact projected primitive and strict size-fifteen scalar failure.")
print("No completed ninth, forward restores or full ordinary order.")
