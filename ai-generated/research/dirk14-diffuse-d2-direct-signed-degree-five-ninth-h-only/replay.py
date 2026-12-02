#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy
from flint import arb, arb_mat, arb_poly

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-full-eight-deflation"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="fcebde7a263d55853eda14c95dbb2ca2947cc19bf4a9bbadb3f01bfa9954a21a"
for line in M0.read_text().splitlines():
    h0,f0=line.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    P=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
E=P["P"]
V=E["P"]["V"]
mov8,s2,lo2,fn0=P["mov8"],E["s2"],E["lo2"],V["fn"]
for n0 in ("A","B","Q","I","Z","D","a","b","AB","X","jacs","root","exact","nz","eq","pp","pe","psub","row",
           "fit","det","hull","dot","int0","old","monic_div"):
    globals()[n0]=V[n0]

tnew=exact("39/5")
# Shared sixth and seventh live; the exact mixed-primitive coefficient.
hh0=lo2(tnew)
hrho=hh0[5][1][5]/nz(hh0[5][0][5])
nz(pe(hh0[7],hrho));nz(hh0[7][2])
center=[
 "3.81920950235445",
 ".6593059779901048",
 "1.3628490734398069",
 ".24689547084353788",
 ".9282607382399516",
]
def Fs(z):
    v=mov8(tnew,*z)
    return [*v[:4],1000000*v[4]]
def js(z):
    x=[D(p,[I if j==k else Z for j in range(6)])for k,p in enumerate(z)]
    return arb_mat([p.d[:5]for p in Fs(x)])
cen=[B(s).mid()for s in center]
for k in range(6):
    r=js(cen).inv()*arb_mat([[u]for u in Fs(cen)])
    assert all(abs(v)<B("1e-6")for v in r),list(r)
    cen=[(x-y).mid()for x,y in zip(cen,r)]
radius=B("1e-43");box=[t+arb(0,radius.upper())for t in cen]
a0=js(cen).inv()
C=arb_mat([[a0[i,j].mid()for j in range(5)]for i in range(5)])
assert all(C[i,j].is_exact()for i in range(5)for j in range(5))
nz(C.det())
E=arb_mat([[I if i==j else Z for j in range(5)]for i in range(5)])-C*js(box)
k=B("1e-6")
assert all(sum(abs(E[i,j])for j in range(5))<k for i in range(5))
dd=C*arb_mat([[t]for t in Fs(cen)])
assert all(abs(t)+k*radius<radius for t in dd)
tt,d,y8,e,x=box
rr,m=mov8(tnew,*box,extra=True)
for v in (*rr[:5],*m["markrem"],*m["highrem"],*m["toprem"],*m["rr"],m["cs6"]):eq(v)
for u in (m["D"],m["allocation"],m["piv"],m["q"],m["h8"],m["d8"],m["ds"],m["height_den"]):nz(u)
assert B("9.468e-7")<rr[5]<B("9.470e-7")

fn1=FunctionType(fn0.__code__,{**fn0.__globals__,"t6":tnew,"tau":tt,"scale":s2})
_,v=fn1(d,y8,e,full=True)
T=arb_poly(v["T"]);K=v["K"]
froot=[root(T,l,r,Q("1e-29"))for l,r in ((".034",".042"),(".548",".553"))]
xa=[*v["pph"],I,b,a,x,*froot]
assert len(xa)==14
for i,u in enumerate(xa):
    nz(v["lam"](u/e))
    for p in xa[:i]:assert abs(u-p)>B(".0072")
assert B("-.01470")<x-v["pph"][6]<B("-.01467")
for u in [a,b,x,*froot]:
    eq(T(u));nz(T.derivative()(u))
O=arb_poly(hull(xa))
for p in (O-arb_poly(pp([Z,-K,K],pp(v["H7"],v["T"])))).coeffs():eq(p)
Iv=[nz(pe(int0(hull(xa[:i]+xa[i+1:])),I))for i in range(14)]
w=[u/nz(O.derivative()(t))for t,u in zip(xa,Iv)]
assert all(abs(v)>B("3.98e-10")for v in w)
g=[Z if j in (0,8,9)else nz(K*t*v["lam"](t/e)/N)for j,(t,N) in enumerate(zip(xa,Iv))]
for k,j in zip(g,v["gall"]):eq(k-j)
for j in (*range(1,8),*range(10,14)):eq(Iv[j]*g[j]-K*xa[j]*v["lam"](xa[j]/e))
for j in range(14):eq(dot(w,[t**j for t in xa])-I/(j+1))
err=dot(w,[t**14 for t in xa])-I/15
assert B("-4.036e-8")<err<B("-4.034e-8")
z=x/e;g9=g[11]
ys0,gs0,_,F6,rj,jr,rho,g7,s,q,lam,PP,QQ,U,rm,d6,sev=s2(tnew,tt,d)
donors=[tt,y8,z];gh=[g[6],g[7],g9]
DE=[[h*t**j-pe(p,t)for h,t in zip(gh,donors)]for j,p in enumerate(rj)]
nz(det(DE))
ds=A["solve"](DE,[g9*pe(p,z)/v["lam"](z)-pe(k,z)for p,k in zip(U,jr)])
ret=row([b-dot(ds,[t**j for t in donors])for j,b in enumerate(v["sva"](z,g9))],ys0)+ds
ii=[*range(8),11,12,13]
io=ii[:9]
earlier=[*v["ys"],z]
r6=psub([0,0,0,0,0,0,1],F6)[:6]
for i,r0 in enumerate([*v["rows"],ret]):
    assert len(r0)==i+1
    t=earlier[i];h=g[io[i]]
    rw=[e*w[io[i]]*a/nz(w[io[j]])for j,a in enumerate(r0)]+[Z]*(8-i)
    assert all(a==0 for a in rw[i+1:])
    read=lambda f:dot(rw,[w[l]*f(y,g[l])for l,y in zip(io,earlier)])/(e*w[io[i]])
    for j,u in enumerate(v["sva"](t,h)):eq(read(lambda y,g:y**j)-u)
    u=pe(int0(r6),t)+h*dot(r6,v["rat"](t))+sum(r0[j]*pe(F6,earlier[j])for j in range(6,len(r0)))
    eq(read(lambda y,g:y**6)-u)
    for j,u in enumerate(v["mar"](t)):eq(read(lambda y,g:g*y**j)-h*u)
F=((X-1)*AB)**2
Uold=[F.derivative(),X*F.derivative(),F]
M0=[[p(xa[j])for j in ii[8:]]for p in Uold]
nz(det(M0))
yy=[a/e for a in xa];hh=[h/v["lam"](y)for h,y in zip(g,yy)]
hs=[]
for ff,Jf in ((hh,lambda y:Z),([y**6 for y in yy],lambda y:y**7/7)):
    f=[ff[j]for j in io]
    base=fit([(dot(v["rows"][j],f[:j+1])-Jf(yy[j]))/nz(hh[j])for j in range(1,7)],yy[1:7])
    qs=[hh[j]*pe(base,yy[j])for j in ii]
    for p in Uold:eq(sum(w[j]*p(xa[j])*q for q,j in zip(qs,ii)))
    dep=dot(v["rows"][7],f[:8])-Jf(y8)-qs[7]
    qv=A["solve"](M0,[-w[7]*dep*p(xa[7])for p in Uold])
    qs[7]+=dep
    for k,j in enumerate(ii[8:]):qs[8+k]+=qv[k]/nz(w[j])
    for p in Uold:eq(sum(w[j]*p(xa[j])*q for q,j in zip(qs,ii)))
    hs.append(dot(ret,f)-Jf(z)-qs[8])
scale0=nz(pe(F6,z)*(z-tt)*(z-y8))/nz(Iv[11])
for d0,d1 in zip(hs,rr[4:]):eq(d0-scale0*d1)
eq(hs[0]);assert B("-103.73")<hs[1]<B("-103.72")
assert B("2.3668")<old((I-a)/(I-b),I-b,[*xa[1:8],*xa[11:]])<B("2.3670")
P0,r0=monic_div(arb_poly(jacs[6])-arb_poly(jacs[5])*(arb_poly(jacs[6])(b)/nz(arb_poly(jacs[5])(b))),AB)
for u in r0:eq(u)
PH=arb_poly(hull([*xa[1:8],*xa[11:]]))
IC=arb_poly([sum(O[j]/(j-i)for j in range(i+1,15))for i in range(14)])
_,r0=monic_div(P0*IC*(1/K),PH)
for u in r0[5:]:eq(u)
gam=arb_poly(r0[:5]);nz(gam[4])
_,l0=monic_div(gam,arb_poly([e*e/q,s*e/q,1]))
assert B("-3.46")<l0[1]<B("-3.45")
print("Outward five-variable contraction on the genuine separated exterior degree-five ninth.")
print("Fourteen scalar and eleven cofactor identities, all 90 original reverse comparisons, and original old guards.")
print("The independently replayed true h discrepancy vanishes; the independent scalar-six discrepancy is strictly below -103.72.")
print("This is not a complete ninth high closure or an ordinary-order or stage bound.")
