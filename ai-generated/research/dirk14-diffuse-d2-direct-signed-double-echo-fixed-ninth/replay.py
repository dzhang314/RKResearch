#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import arb_mat,arb_poly

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-double-echo-eight"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="328a19398a7d661dc6801f2ae2fb92cdad58bdde73c66e53a24ea88a3ad2da57"
for l in M.read_text().splitlines():
    hg,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==hg
with redirect_stdout(StringIO()) as cap:
    G=runpy.run_path(str(D/"replay.py"))
assert cap.getvalue()==(D/"expected.txt").read_text()
for n in ("seeds","point","B","I","Z","echo","tube","epoly","tpoly","root","hull","nz","mom","eq","v","wb","PP",
          "dot","X","ap","F6","t","L","H","S","Qa","Cq","L5","Jr6","Pr6","Lv","donors"):
    globals()[n]=G[n]

witness=[]
for i,(s0,boxes,zt,gap0) in enumerate(seeds):
    c=Q(s0);rw=Q("1e-56");p=point(B(c),i)
    ss=B(c-rw).union(B(c+rw));headY,headG=echo(ss)
    ee=tube(epoly(ss,headY,headG),p.eta,"1e-43",*p.etaT)
    TT,xx,HH,sur=tpoly(ss,ee,headY,headG)
    aa=tube(TT,p.a,"1e-28",*p.aT);bb=tube(TT,p.b,"1e-28",*p.bT)
    f0=[tube(TT,root(p.T,*f,Q("1e-76")),"1e-28",*f)for f in boxes]
    sites=[*xx,I,bb,aa,*f0];ps=[a/ee for a in sites];om=hull(sites)
    cv=[nz(mom(hull(sites[:i]+sites[i+1:])))for i in range(14)]
    ww=[a/nz(om.derivative()(b))for a,b in zip(cv,sites)]
    K0=I/nz(TT[5])
    gg0=[Z if i in (0,8,9)else nz(K0*x*(1+ss*x/ee)/q)for i,(x,q)in enumerate(zip(sites,cv))]
    for j in range(8):eq(gg0[j]-headG[j])
    hs=[g/nz(1+ss*z)for z,g in zip(ps,gg0)]
    baseline=lambda f:arb_poly.interpolate(headY[1:7],[dot(rows[i],f[:i+1])/nz(hs[i])for i in range(1,7)])
    tar=lambda t,g:[t**(j+1)/(j+1)+g*p(t)for j,p in enumerate(PP)]
    rows=[[wb(t)for t in row]for row in v["A"][:6]]
    sol=lambda m,a:list(arb_mat(m).solve(arb_mat([[x]for x in a])))
    for y0,g0 in zip(headY[6:],headG[6:]):rows.append(sol(donors,tar(y0,g0))+[Z]*(len(rows)-5))
    f1=hs;f2=[g*z**3 for z,g in zip(ps,gg0)]
    p1,p2=baseline(f1),baseline(f2)
    F=((X-1)*(X-aa)*(X-bb))**2
    U0=[F.derivative(),X*F.derivative(),F]
    A0=[[q(x)for x in f0]for q in U0]
    copies=(11,12,13)
    targets=[]
    for f,p in zip((f1,f2),(p1,p2)):
        q=[h*p(u)for h,u in zip(hs,ps)]
        r=dot(rows[7],f[:8]);delta=ww[7]*(r-q[7])
        c=sol(A0,[-delta*r0(sites[7])for r0 in U0])
        q[7]=r
        for j,z in zip(copies,c):q[j]+=z/ww[j]
        for r0 in U0:eq(sum(wj*r0(x)*v for j,(wj,x,v) in enumerate(zip(ww,sites,q)) if j not in (8,9,10)))
        targets.append(q)
    r0=L["r0"]
    U6=[ap(r0),ap((t*r0).rem(F6)),ap(L["r2"])]
    Jr=[p.integral()for p in U6]
    Pr=[sum((p[j]*u for j,u in enumerate(PP)),arb_poly())for p in U6]
    for ix in copies:
        z,k=ps[ix],gg0[ix]
        ty=[*headY[6:],z];hy=[*headG[6:],k]
        M9=[[g0*y0**j-p(y0)for y0,g0 in zip(ty,hy)]for j,p in enumerate(U6)]
        Q0=[H(z),S(z),Qa(z)-ss*Cq*L5(z)/nz(1+ss*z)]
        V9=[k*(w-p(z))-q(z)for w,p,q in zip(Q0,Pr,Jr)]
        dp=sol(M9,V9)
        for m,v0 in zip(M9,V9):eq(dot(m,dp)-v0)
        rr=sol(donors,[w0-dot(dp,[y0**j for y0 in ty])for j,w0 in enumerate(tar(z,k))])+dp
        u0=[*headY,z];g1=[*headG,k];w1=[*ww[:8],ww[ix]]
        raw=[ee*w1[-1]*q/nz(wj)for q,wj in zip(rr,w1)]
        for j,v0 in enumerate(tar(z,k)):eq(dot(raw,[wz*y0**j for wz,y0 in zip(w1,u0)])/(ee*w1[-1])-v0)
        r6out=Jr6(z)+k*Pr6(z)+dot(dp,[Lv(y0)for y0 in ty])
        eq(dot(raw,[wz*y0**6 for wz,y0 in zip(w1,u0)])/(ee*w1[-1])-r6out)
        for j,v0 in enumerate(Q0):eq(dot(raw,[wz*g0*y0**j for wz,g0,y0 in zip(w1,g1,u0)])/(ee*w1[-1])-k*v0)
        res=[dot(rr,[*f[:8],f[ix]])-q[ix] for f,q in zip((f1,f2),targets)]
        witness.append((res,nz(arb_mat(M9).det())))
    print("All three literal receiver choices pass ten original low reads with live marked pivots.")
bounds=[
    (("1.819","1.821"),("-.237","-.235")),
    (("6.028","6.031"),("-1.375","-1.373")),
    (("15.12","15.14"),("-4.577","-4.574")),
    ((".02316",".02319"),("-.000138","-.000136")),
    (("1.857","1.860"),("-.969","-.965")),
    (("1.118","1.120"),("-3.697","-3.693")),
]
assert len(witness)==len(bounds)==6
for (res,det),bb in zip(witness,bounds):
    for e0,(l,r) in zip(res,bb):
        assert B(l)<e0<B(r)
print("All six receiver placements have individually strict, opposed high debts; none pays the fixed projection.")
print("Fixed echo pairs only: no exclusion of moving or different real geometries, and no stage bound.")
