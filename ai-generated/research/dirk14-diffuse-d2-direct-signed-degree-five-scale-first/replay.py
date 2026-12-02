#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-exterior-eight"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="67dd2a68090dc0b88706914d7ab1095bb98fbbf9b5a7a889295d8cfba9b9c0e2"
for line in M0.read_text().splitlines():
    h0,f0=line.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    V=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
for n0 in ("B","I","Z","Q","X","AB","T","K","t6","tau","d7","eta","a","b","o","xa","r6","g","om","scale",
           "arb_poly","der","hull","pe","det","dot","int0","monic_div","jacs","norms","eq","nz","root","old"):
    globals()[n0]=V[n0]

# Inverse Gram attachment from the first six paid proper sites, independent of the eighth.
ys0,gs0,_,F6,rj,jr,rho,g7,s,q,ll,PP,QQ,U,rem,d6,sev=scale(t6,tau,d7)
proper=[*ys0[1:],tau];gp=[*gs0[1:],g7]
assert len(proper)==6
DHP=der(hull(proper))
dm=[v*o["lam"](v)/(nz(g0)*nz(pe(DHP,v)))for v,g0 in zip(proper,gp)]
jac=[arb_poly(p)for p in jacs]
cf=[(jac[j](a)*jac[6](b)-jac[j](b)*jac[6](a))/norms[j]for j in range(7)]
eq(cf[5]);eq(cf[6]);nz(cf[4])
Q4=sum((z*p for z,p in zip(cf[:5],jac[:5])),start=arb_poly([Z]))
assert Q4.degree()==4;nz(Q4[4])
PS=arb_poly([Q4[j]*sum(c*v**j for c,v in zip(dm,proper))for j in range(5)])
assert PS.degree()==4
nz(PS[4]);eq(PS(eta));nz(PS.derivative()(eta))
def preatch(e):
    HPP=arb_poly(hull([e*t for t in proper]))
    Uc=[-sum(c*jac[j](e*t)for c,t in zip(dm,proper))/e**4/norms[j]for j in range(6)]
    UA=sum((z*p for z,p in zip(Uc,jac[:6])),start=arb_poly([Z]))
    lam=-UA(b)/nz(jac[6](b))
    VV=UA+lam*jac[6]
    return HPP,UA,lam,VV
HPP,UA,scaleK,VV=preatch(eta)
eq(VV(a));eq(VV(b))
eq(scaleK-1/K);nz(scaleK)
for r0 in (VV-(X-xa[7])*T).coeffs():eq(r0)
om2=X*(X-1)*HPP*VV*(1/scaleK)
for r0 in (om2-om).coeffs():eq(r0)
rp,rr=monic_div(VV*(1/scaleK),AB)
for r0 in rr:eq(r0)

for k,i in enumerate((7,11,12,13)):
    z=xa[i]/eta;gi=g[i]
    D0=[g7*tau**j-pe(r,tau)for j,r in enumerate(rj)]
    D1=[gi*z**j-pe(r,z)for j,r in enumerate(rj)]
    rhs=[gi*pe(u,z)/o["lam"](z)-pe(p,z)for u,p in zip(U,jr)]
    v=det([D0,D1,rhs])
    if k==0:eq(v)
    else:
        ml,mh=(("-.923","-.922"),("-1.766","-1.765"),("-4888","-4887"))[k-1]
        assert B(ml)<v<B(mh)

ee=root(PS,"-.2651","-.2648",Q("1e-41"))
QQP,rP=monic_div(PS,(X-eta)*(X-ee))
for v in rP:eq(v)
assert QQP[1]**2-4*QQP[0]*QQP[2]<0
print("Exact scale quartic recovered before the eighth, with exactly one positive and one negative simple root on the fixed head.")
GH,U0,l0,V0=preatch(ee)
nz(l0);eq(V0(a));eq(V0(b))
PPol,remPol=monic_div(V0*(1/l0),AB)
for tt in remPol:eq(tt)


extraE=[root(PPol,l,r,Q("1e-27"))for l,r in ((".1013",".1016"),(".3014",".3017"),(".5380",".5384"),(".9242",".9247"))]
eall=[Z,*[ee*t for t in proper],I,b,a,*extraE]
assert len(eall)==14
for i,t in enumerate(eall):
    nz(o["lam"](t/ee))
    for z in eall[:i]:assert abs(t-z)>B(".001")
negh=arb_poly(hull(eall))
for c in (negh-X*(X-1)*GH*V0*(1/l0)).coeffs():eq(c)
ni=[nz(pe(int0(hull(eall[:i]+eall[i+1:])),I))for i in range(14)]
nw=[u/nz(negh.derivative()(t))for t,u in zip(eall,ni)]
ng=[Z if i in (0,7,8)else nz(t*o["lam"](t/ee)/(nz(l0)*v))for i,(t,v) in enumerate(zip(eall,ni))]
for t0,t1 in zip(ng,[Z,*gp]):eq(t0-t1)
for j in range(14):eq(dot(nw,[t**j for t in eall])-I/(j+1))
for j in (*range(1,7),*range(9,14)):eq(ni[j]*ng[j]-eall[j]*o["lam"](eall[j]/ee)/l0)
nr=nz(dot(nw,[t**14 for t in eall])-I/15)
assert all(abs(x)>B("1.5e-14")for x in nw)
assert B("8.300e-8")<nr<B("8.302e-8")
ngood=0
for i,(rk,t,gi) in enumerate(zip(o["rows"][:7],o["ys"][:7],ng)):
    assert len(rk)==i+1
    rw=[ee*nw[i]*x/nz(nw[j])for j,x in enumerate(rk)]+[Z]*(6-i)
    assert len(rw)==7 and all(z==0 for z in rw[i+1:])
    sc=lambda f:dot(rw,[nw[j]*f(u,ng[j])for j,u in enumerate(o["ys"][:7])])/(ee*nw[i])
    for j,v in enumerate(o["sva"](t,gi)):eq(sc(lambda u,g:u**j)-v)
    z=pe(int0(r6),t)+gi*dot(r6,o["rat"](t))
    z+=sum(rk[j]*pe(F6,o["ys"][j])for j in range(6,len(rk)))
    eq(sc(lambda u,g:u**6)-z)
    for j,v in enumerate(o["mar"](t)):eq(sc(lambda u,g:u**j*g)-gi*v)
    ngood+=10
assert ngood==70
zz=old((I-a)/(I-b),I-b,[*eall[1:7],*extraE])
assert B("2.3668")<zz<B("2.3670")
print("Negative scale: fourteen scalar and eleven live height identities, strict scalar defect, 70 original chronological checks, and original old guards.")
for i,t in enumerate(extraE,start=10):
    y1=t/ee;g1=ng[i]
    D7=[g7*tau**j-pe(p,tau)for j,p in enumerate(rj)]
    D8=[g1*y1**j-pe(p,y1)for j,p in enumerate(rj)]
    R8=[g1*pe(p,y1)/o["lam"](y1)-pe(p0,y1)for p,p0 in zip(U,jr)]
    m=nz(det([D7,D8,R8]))
    ml,mh=(("-.549","-.548"),("-114.68","-114.66"),("-3030.3","-3030.2"),("-83469","-83468"))[i-10]
    assert B(ml)<m<B(mh)
print("All seven alternate literal eighth choices have a strictly nonzero original mark determinant. The fixed head has only the previously paid eighth.")
