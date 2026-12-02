#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType,SimpleNamespace
import runpy
from flint import arb_mat,arb_poly,ctx

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-double-echo-eight"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="328a19398a7d661dc6801f2ae2fb92cdad58bdde73c66e53a24ea88a3ad2da57"
for l in M.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as b0:
    S=runpy.run_path(str(D/"replay.py"))
assert b0.getvalue()==(D/"expected.txt").read_text()
for n in ("W","L","v","B","I","Z","X","nz","hull","root","sn","ap","wb","dot","wm","mom","echo","epoly","tpoly","orient",
          "tube","eq","J6","J5","jac","PP","H","Qa","L5","Cq","Lv","Jr6","Pr6","donors","Ye","Ee"):
    globals()[n]=S[n]
ctx.dps=355
S0=S["S"]
rho=wb(L["rh0"]);ev=ap(L["e"])
p0=Ye.integral()
def other(s):
    yy,gg=echo(s)
    t,y=yy[-2:]
    gt,g0=gg[-2:]
    et=nz((t-rho)*gt-ev(t));ey=nz((y-rho)*g0-ev(y))
    d=nz(p0(y)/nz(Ye(y)))
    dy=nz(y-t)
    dl=nz(d*(y-rho)+(d/dy-1)*Ee(y))
    gap=nz(-d*ey/dl)
    k=nz(g0+gap);E=nz(gap*Ee(y))
    tap=nz(d*E/(dy*et))
    return yy,[*gg[:-1],k],d,tap,g0
cases=[
    ("-.800756091097948962426074692975909389688883084481478276684352",
     (".217",".222"),(".073",".082"),(".514",".522"),
     [("-.402","-.400"),(".7425",".7430"),(".9174",".9179")],("1.4358","1.4362"),".0065"),
    ("-.776459779541917208451413352821559151501847265293476399066566",
     (".196",".208"),(".169",".223"),(".559",".566"),
     [(".2821",".2826"),(".7704",".7710"),(".9267",".9272")],("1.4150","1.4153"),".0127")
]
def point(ss,case):
    _,et,at,bt,*_=case
    y,g,*_=other(ss)
    ep=epoly(ss,y,g)
    eta=root(ep,*et,Q("1e-105"))
    T,xx,H7,top=tpoly(ss,eta,y,g)
    a=root(T,*at,Q("1e-80"));b=root(T,*bt,Q("1e-80"))
    return SimpleNamespace(eta=eta,T=T,a=a,b=b,ori=orient(a,b))
def solve(C,f):
    M=arb_mat(C);nz(M.det())
    return list(M.solve(arb_mat([[e]for e in f])))
for i,case in enumerate(cases):
    s0,et,at,bt,ft,zt,gp=case
    c=Q(s0);w0=Q("1e-54");lo,hi=c-w0,c+w0
    assert sn(point(B(lo),case).ori)*sn(point(B(hi),case).ori)==-1
    pc=point(B(c),case)
    s=B(lo).union(B(hi))
    y,g,d,tap,g0=other(s)
    assert abs(g0-g[-1])>B(".008")
    if i==0:assert B("3.493")<d<B("3.494") and B(".00030")<tap<B(".00032")
    else:assert B(".1961")<d<B(".1963") and B("-.00030")<tap<B("-.00028")
    ep=epoly(s,y,g)
    nz(ep[6])
    eta=tube(ep,pc.eta,"1e-41",*et)
    T,x,H7,top=tpoly(s,eta,y,g)
    eq(top);assert T.degree()==5
    a=tube(T,pc.a,"1e-27",*at);b=tube(T,pc.b,"1e-27",*bt)
    extra=[tube(T,root(pc.T,*f,Q("1e-78")),"1e-27",*f)for f in ft]
    eq(orient(a,b));nz(J6(b));nz(J5(a)*J6(b)-J5(b)*J6(a))
    K=I/nz(T[5])
    xs=[*x,I,b,a,*extra]
    assert len(xs)==14
    for j,z in enumerate(xs):
        nz(1+s*z/eta)
        for t in xs[:j]:assert abs(t-z)>B(gp),(t,z,abs(t-z))
    om=hull(xs)
    for z in (om+K*X*(1-X)*H7*T).coeffs():eq(z)
    Ii=[nz(mom(hull(xs[:j]+xs[j+1:])))for j in range(14)]
    ww=[u/nz(om.derivative()(z))for u,z in zip(Ii,xs)]
    assert all(abs(q)>B("5.9e-11")for q in ww)
    gv=[Z if j in (0,8,9)else nz(K*z*(1+s*z/eta)/Ii[j])for j,z in enumerate(xs)]
    for j,t in enumerate(g):eq(gv[j]-t)
    for j in (*range(1,8),*range(10,14)):eq(Ii[j]*gv[j]-K*xs[j]*(1+s*xs[j]/eta))
    for j in range(14):eq(dot(ww,[t**j for t in xs])-I/(j+1))
    df=nz(dot(ww,[t**14 for t in xs])-I/15);eq(df-K*wm(H7*T))
    dl,dh=[("-1.328e-7","-1.326e-7"),("-1.232e-8","-1.229e-8")][i]
    assert B(dl)<df<B(dh)
    print("Live scalar orientation IVT, fourteen moments, eleven cofactor identities, separated signed masses and strict next scalar failure.")
    A0=[[wb(t)for t in row]for row in v["A"][:6]]
    target=lambda t,g:[t**(j+1)/(j+1)+g*p(t)for j,p in enumerate(PP)]
    Qv=lambda t:[H(t),S0(t),Qa(t)-s*Cq*L5(t)/nz(1+s*t)]
    a0,b0=y[6:]
    A0.append(solve(donors,target(a0,g[6]))+[Z])
    A0.append(solve(donors,[z-tap*a0**j-d*b0**j for j,z in enumerate(target(b0,g[7]))])+[tap,d])
    assert A0[6][6]==0
    for j,(ak,t,gk) in enumerate(zip(A0,y,g)):
        ar=[eta*ww[j]*z/nz(ww[k])for k,z in enumerate(ak)]+[Z]*(8-len(ak))
        assert len(ar)==8 and all(z==0 for z in ar[j+1:])
        val=lambda ff:dot(ar,[w*ff(t,g)for w,t,g in zip(ww[:8],y,g)])/(eta*ww[j])
        for k,z in enumerate(target(t,gk)):eq(val(lambda t,g:t**k)-z)
        z=Jr6(t)+gk*Pr6(t)+(tap*Lv(a0)+d*Lv(b0)if j==7 else Z)
        eq(val(lambda t,g:t**6)-z)
        for k,z in enumerate(Qv(t)):eq(val(lambda t,g:g*t**k)-gk*z)
    print("All original 56 scalar and 24 marked raw comparisons with live opposite eighth self and incoming tap.")
    J7=jac(7)[0]
    c5,c6=solve([[J5(z),J6(z)]for z in (a,b)],[-J7(z)for z in (a,b)])
    pp,rm=W["divmon"](J7+c6*J6+c5*J5,(X-a)*(X-b))
    for r in rm:eq(r)
    eq(mom((X*pp).integral()*((X-1)*(X-b)*(X-a))**2))
    def oldroot(p,l,r,n):
        assert (l,r)==("1.54","1.555")
        return root(p,*zt,Q("1e-24"))
    old0=S["old0"]["old_guard"]
    old=FunctionType(old0.__code__,{**old0.__globals__,"root":oldroot})
    sc=nz(I-b)
    assert B(zt[0])<old((I-a)/sc,sc,[*x[1:],*extra])<B(zt[1])
    print("Original old 72+200, all eligible restore divisors, live rank and paired primitive at the same point.")
print("Two opposite-height actual eights only, not a completed ninth or ordinary tableau.")
