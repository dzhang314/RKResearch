#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import arb_poly

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-negative-eights"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="5b6dff165b91872788f93453c3e4ab78bbdc1730596bae74459846e16705eb62"
for line in M0.read_text().splitlines():
    h0,f0=line.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    P=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
V=P["P"];leaves=P["leaves"]
for n0 in ("B","I","Z","A","X","a","b","AB","eta","tau","t6","scale","jacs","nz","eq","monic_div",
           "pe","det","hull","fit","dot","row","psub","int0","d7","y","o","xa","w","g"):
    globals()[n0]=V[n0]

def projective(data):
    z0,d8,e=data["box"];d7=z0
    o=data["o"];xa=data["xa"];w=data["w"];g=data["g"];K=o["K"]
    ys0,gs0,_,F6,rj,jr,rho,g7,s,q,ll,PP,QQ,U,rm,d6,sev=scale(t6,tau,d7)
    la=o["lam"];nz(q)
    yy=[X0/e for X0 in xa];hh=[u/la(t)for u,t in zip(g,yy)]
    P0,r0=monic_div(arb_poly(jacs[6])-arb_poly(jacs[5])*(arb_poly(jacs[6])(b)/nz(arb_poly(jacs[5])(b))),AB)
    for r in r0:eq(r)
    O=arb_poly(hull(xa))
    IC=arb_poly([sum(O[m]/(m-j)for m in range(j+1,15))for j in range(14)])
    Hp=arb_poly(hull([*xa[1:8],*xa[11:]]))
    _,r0=monic_div(P0*IC*(1/K),Hp)
    for r in r0[5:]:eq(r)
    nG=arb_poly(r0[:5])
    _,gam=monic_div(nG,arb_poly([e*e/q,s*e/q,1]))
    g0,g1=gam[0],gam[1]*e
    N=g0*g0+g1*g1
    assert N>B("1e-6")
    FF=((X-1)*AB)**2
    U0=[FF.derivative(),X*FF.derivative(),FF]
    ids=[*range(8),11,12,13]
    A0=[[p(xa[j])for j in ids[8:]]for p in U0]
    nz(det(A0))
    ffs=(hh,[h*t for h,t in zip(hh,yy)],[t**6 for t in yy])
    JS=(lambda t:Z,lambda t:Z,lambda t:t**7/7)
    Yout=[]
    for f,J0 in zip(ffs,JS):
        P=fit([(dot(o["rows"][k],f[:k+1])-J0(yy[k]))/nz(hh[k])for k in range(1,7)],yy[1:7])
        B0=[hh[j]*pe(P,yy[j])for j in ids]
        dr=dot(o["rows"][7],f[:8])-J0(yy[7])-B0[7]
        C=A["solve"](A0,[-w[7]*dr*p(xa[7])for p in U0])
        B0[7]+=dr
        for k,j in enumerate(ids[8:]):B0[8+k]+=C[k]/w[j]
        for p in U0:eq(sum(w[j]*p(xa[j])*t for j,t in zip(ids,B0)))
        Yout.append(B0)
    defects=[]
    for k,j in enumerate(ids[8:]):
        t,gj=yy[j],g[j]
        xx=[tau,yy[7],t];gh=[g[6],g[7],gj]
        M0=[[h*x**i-pe(P,x)for h,x in zip(gh,xx)]for i,P in enumerate(rj)]
        mark=nz(det(M0))
        mu=A["solve"](M0,[gj*pe(q0,t)/la(t)-pe(r,t)for q0,r in zip(U,jr)])
        rr=row([z-dot(mu,[x**i for x in xx])for i,z in enumerate(o["sva"](t,gj))],ys0)+mu
        raw=[e*w[j]*x/w[i]for i,x in zip([*range(8),j],rr)]
        read=lambda f:dot(raw,[w[i]*f(yy[i],g[i])for i in [*range(8),j]])/(e*w[j])
        for u,z in enumerate(o["sva"](t,gj)):eq(read(lambda y,g:y**u)-z)
        r6=psub([0,0,0,0,0,0,1],F6)[:6]
        zz=pe(int0(r6),t)+gj*dot(r6,o["rat"](t))+dot(mu,[pe(F6,x)for x in xx])
        eq(read(lambda y,g:y**6)-zz)
        for i,z in enumerate(o["mar"](t)):eq(read(lambda y,g:g*y**i)-gj*z)
        de=[dot(rr,[*f[:8],f[j]])-J0(t)-Z0[8+k]for f,J0,Z0 in zip(ffs,JS,Yout)]
        check=lambda t:0 in t and abs(t)<B("1e-5")
        assert check(g0*de[0]+g1*de[1])
        P=(g1*de[0]-g0*de[1])/N
        assert check(g1*P-de[0]) and check(-g0*P-de[1])
        nz(P);nz(de[2])
        defects.append((P,de[2],mark))
    return (g0,g1),defects
case0=dict(box=(d7,y,eta),o=o,xa=xa,w=w,g=g)

for c,sgn in zip([case0,*leaves],
                 (((1,1),(1,1),(-1,1)),((1,-1),(-1,1),(1,-1)),((-1,1),(1,-1),(1,-1)))):
    q,r=projective(c)
    for (h,z,p),(s0,s1) in zip(r,sgn):
        assert s0*h>B(".007") and s1*z>B(3)
print("The original h and hY deviations satisfy the exact remainder relation on all three guarded scalar-plus-eight fixtures.")
print("All nine actual ninth choices have live mark squares and thirty original reads per attachment; both projected debts fail strictly at each.")
print("The projective test excludes only those fixed receiver sets. No omitted linear remainder axis or full-order claim.")
