#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import arb_mat

R=Path(__file__).resolve().parents[1]
def load(name,hash):
    D=R/("dirk14-diffuse-d2-direct-signed-degree-five-"+name)
    M=D/"SHA256SUMS"
    assert sha256(M.read_bytes()).hexdigest()==hash
    for line in M.read_text().splitlines():
        hh,f=line.split(maxsplit=1)
        assert sha256((D/f).read_bytes()).hexdigest()==hh
    with redirect_stdout(StringIO()) as cap:
        A=runpy.run_path(str(D/"replay.py"))
    assert cap.getvalue()==(D/"expected.txt").read_text()
    return A

H=load("ninth-h-only","ca099ae2263380abc9e3e4eebc74f0aa26d8c2b8f28b4d1860d4e547ceb3650c")
T=load("transverse-old-orientation","f4e02ff6426a20d31d04592d87b4027c6ac0de750919ab530a0ae753e005e6fc")
for key in ("I","Z","B","D","dot","pe","eq","nz","a","b","s2","tnew"):
    globals()[key]=H[key]
D.__init__.__globals__["n"]=6
from flint import arb,arb_poly
from types import FunctionType
V=H["V"];A=V["A"];C=H["P"]
for key in ("pp","pd","psub","pm","der","hull","row","fit","det","int0","old0","monic_div"):
    globals()[key]=V[key]
Jall=T["Jall"];Jnorm=C["norms"];circuit=C["residual_circuit8"]
b=V["exact"]("37922/50000")

def fs(tau,d,y,e,x,a,full=False):
    v,u=circuit(s2,Z,I,a,b,Jall,Jnorm)(tnew,tau,d,y,e,x,extra=True)
    chi,cc,pstar,rest=T["orientation"](a,b,Jall,I,Z)
    f=[*v[:5],chi]
    if full:
        return f,v,u,cc,pstar,rest
    return f

cen=list(map(lambda s:B(s).mid(),("3.793369",".6478146","1.353032",".2456136",".9269103","-.04991")))
def jac(z):
    ds=[D(w,[I if i==j else Z for i in range(6)])for j,w in enumerate(z)]
    return arb_mat([v.d for v in fs(*ds)])
for _ in range(7):
    v=jac(cen).inv()*arb_mat([[r]for r in fs(*cen)])
    assert all(abs(t)<B(".0001")for t in v),v
    cen=[(t-p).mid()for t,p in zip(cen,v)]
r=B("1e-55");box=[t+arb(0,r.upper())for t in cen]
C0=jac(cen).inv()
PC=arb_mat([[C0[i,j].mid()for j in range(6)]for i in range(6)])
assert all(PC[i,j].is_exact()for i in range(6)for j in range(6))
nz(PC.det())
E=arb_mat([[I if i==j else Z for j in range(6)]for i in range(6)])-PC*jac(box)
theta=B("1e-8")
assert all(sum(abs(E[i,j])for j in range(6))<theta for i in range(6))
assert all(abs(v)+theta*r<r for v in PC*arb_mat([[u]for u in fs(*cen)]))
f,rr,U,c,pstar,rest=fs(*box,full=True)
for u in (*f,*rest,*U["rr"],*U["markrem"],*U["highrem"],*U["toprem"],U["cs6"]):eq(u)
for u in (U["q"],U["height_den"],U["h8"],U["d8"],U["piv"],U["D"],U["allocation"],c[1],c[2]):nz(u)
tau,d,y,e,x,a=box
assert B("-.049911")<a<B("-.049909")
assert B("-.15")<c[2]/c[1]<B("-.09")
assert B(".24561")<e<B(".24562")

R0,d0=monic_div(arb_poly(U["T"])*U["K"],arb_poly(hull([a,b,x])))
for p in d0:eq(p)
dis=R0[1]**2-4*R0[0];assert dis>0
z0,z1=(-R0[1]-dis.sqrt())/2,(-R0[1]+dis.sqrt())/2
ys=U["ys"];XX=[*[e*t for t in ys],I,b,a,x,z0,z1]
assert len(XX)==14
for i,t in enumerate(XX):
    nz(U["lam"](t/e))
    for p in XX[:i]:assert abs(p-t)>B(".0047")
Ω=arb_poly(hull(XX))
for u in (Ω-arb_poly(U["O"])).coeffs():eq(u)
Iv=[nz(pe(int0(hull(XX[:i]+XX[i+1:])),I))for i in range(14)]
w=[v/nz(Ω.derivative()(t))for t,v in zip(XX,Iv)]
assert all(abs(t)>B("4.3e-10")for t in w)
g=[Z if j in (0,8,9)else nz(U["K"]*t*U["lam"](t/e)/v)for j,(t,v) in enumerate(zip(XX,Iv))]
for j in (*range(1,8),*range(10,14)):eq(Iv[j]*g[j]-U["K"]*XX[j]*U["lam"](XX[j]/e))
for j in range(14):eq(dot(w,[t**j for t in XX])-I/(j+1))
bush=nz(dot(w,[t**14 for t in XX])-I/15)
for t,v in zip(g[:8],U["gall"]):eq(t-v)

ts,gh,rows,F6,rj,jr,rho,g7,s,q,ll,PP,QQ,M,rem,d6,sev=s2(tnew,tau,d)
nz(d6);nz(d)
csc=lambda Y,g:[Y**(j+1)/(j+1)+g*pe(p,Y)/nz(U["lam"](Y))for j,p in enumerate(PP)]
mo=lambda Y:[pe(u,Y)/nz(U["lam"](Y))for u in QQ]
zs=[tau,y,x/e];hs=[g[j]for j in (6,7,11)]
d8=U["d8"];p8=U["h8"]
rows=[*rows,row([v-d*tau**j for j,v in enumerate(csc(tau,g7))],ts)+[d]]
rows.append(row([v-p8*tau**j-d8*y**j for j,v in enumerate(csc(y,g[7]))],ts)+[p8,d8])
DM=[[gg*zz**j-pe(p,zz)for zz,gg in zip(zs,hs)]for j,p in enumerate(rj)]
l1=A["solve"](DM,[g[11]*pe(p,x/e)/nz(U["lam"](x/e))-pe(z,x/e)for p,z in zip(M,jr)])
rows.append(row([v-dot(l1,[t**j for t in zs])for j,v in enumerate(csc(x/e,g[11]))],ts)+l1)
yt=[*ys,x/e];ii=[*range(8),11,12,13];gp=[g[k]for k in ii[:9]]
r6=psub([Z]*6+[I],F6)[:6]
for i,(r0,u,gi) in enumerate(zip(rows,yt,gp)):
    assert len(r0)==i+1
    rw=[e*w[ii[i]]*v/nz(w[ii[k]])for k,v in enumerate(r0)]+[Z]*(8-i)
    assert all(v==0 for v in rw[i+1:])
    read=lambda p:dot(rw,[w[k]*p(t,h)for k,t,h in zip(ii,yt,gp)])/(e*w[ii[i]])
    for j,v0 in enumerate(csc(u,gi)):eq(read(lambda t,g:t**j)-v0)
    eq(read(lambda t,g:t**6)-dot(r6,csc(u,gi))-sum(r0[k]*pe(F6,yt[k])for k in range(6,len(r0))))
    for j,v0 in enumerate(mo(u)):eq(read(lambda t,g:g*t**j)-gi*v0)

F=pp(hull([I,a,b]),hull([I,a,b]))
tests=[der(F),[Z]+der(F),F];ID=ii[8:]
W0=[[pe(p,XX[k])for k in ID]for p in tests];nz(det(W0))
yy=[t/e for t in XX];hh=[u/nz(U["lam"](y))for u,y in zip(g,yy)]
high=[]
for f0,P0 in ((hh,[Z]),([g*t for g,t in zip(hh,yy)],[Z]),([t**6 for t in yy],[Z]*7+[I/7])):
    f=[f0[j]for j in ii[:9]]
    F0=fit([(dot(rows[k],f[:k+1])-pe(P0,yy[k]))/nz(hh[k])for k in range(1,7)],yy[1:7])
    D0=dot(rows[7],f[:8])-pe(P0,y)-hh[7]*pe(F0,y)
    dv=A["solve"](W0,[-w[7]*D0*pe(q,XX[7])for q in tests])
    target=hh[11]*pe(F0,x/e)+dv[0]/w[11]
    high.append(dot(rows[8],f)-pe(P0,x/e)-target)
sc=nz(pe(F6,x/e)*(x/e-y)*(x/e-tau))/Iv[11]
eq(high[0]);eq(high[0]-sc*rr[4]);eq(high[2]-sc*rr[5])
assert B("-65.4")<high[2]<B("-65.2")
nz(high[1])

H0=arb_poly(hull([*XX[1:8],*XX[11:]]))
ii0=arb_poly([sum(Ω[k]/(k-j)for k in range(j+1,15))for j in range(14)])
_,Gamma=monic_div(arb_poly(pstar[1:])*ii0*(I/nz(U["K"])),H0)
for u in Gamma[5:]:eq(u)
_,g0=monic_div(arb_poly(Gamma[:5]),arb_poly([e*e/q,s*e/q,I]))
nz(g0[1]);eq(g0[0]*high[0]+e*g0[1]*high[1]-e**6*c[2]/c[1]*high[2])

def oldroot(p,lo,hi,width):
    assert (lo,hi)==("1.54","1.555")
    a0=nz(p[2]);b0=p[1];c0=p[0];d0=b0*b0-4*a0*c0;assert d0>0
    p0,p1=(-b0-d0.sqrt())/(2*a0),(-b0+d0.sqrt())/(2*a0)
    assert p0<p1 or p1<p0
    return p0 if p0>p1 else p1
ol=FunctionType(old0.__code__,{**old0.__globals__,"root":oldroot})
assert B("2.2")<ol((I-a)/(I-b),I-b,[*XX[1:8],*XX[11:]])<B("2.5")
print("Outward actual moved degree-six old pair, with live new scalar rule and literal h-only ninth.")
print("All 14 scalar, eleven cofactor, ninety original reverse comparisons, and old literal checks pass.")
print("The independent scalar-six defect remains in (-65.4,-65.2), and the third projected discrepancy is nonzero.")
print("This is a separated partial nine-row fixture, not full order or an improved stage bound.")
