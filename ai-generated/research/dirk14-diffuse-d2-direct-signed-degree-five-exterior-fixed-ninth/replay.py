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
for l in M0.read_text().splitlines():
    h0,f0=l.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    V=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
for n0 in ("scale","t6","tau","d7","y","eta","B","Z","X","I","a","b","AB","F","xa","w","g","G","r","o",
           "monic_div","fit","dot","pe","eq","A","nz","det","row","int0","r6","arb_poly"):
    globals()[n0]=V[n0]

# Literal ninth and its two independent high comparisons on the fixed prefix.
ys0,gs0,_,F6,rj,jr,rho,zz,s,q,ll,PP,QQ,U,rem,d6,first=scale(t6,tau,d7)
B3=(X-1)*AB
Ua=[F.derivative(),X*F.derivative(),F]
ii=[*range(8),11,12,13]
M=[[p(xa[j])for j in ii[8:]]for p in Ua]
md=det(M)
assert B("3.79e-7")<md<B("3.80e-7")
yy=[u/eta for u in xa];hh=[u/o["lam"](t)for t,u in zip(yy,g)]
high=[hh,[y**6 for y in yy],[h*y**4 for h,y in zip(hh,yy)]]
JHi=[lambda t:Z,lambda t:t**7/7,lambda t:Z]
base_out=[];full_out=[]
for f,J in zip(high,JHi):
    bf=fit([(dot(o["rows"][i],f[:i+1])-J(yy[i]))/nz(hh[i])for i in range(1,7)],yy[1:7])
    qb=[hh[i]*pe(bf,yy[i])for i in ii]
    for p in Ua:eq(sum(w[i]*p(xa[i])*v for i,v in zip(ii,qb)))
    dr8=dot(o["rows"][7],f[:8])-J(yy[7])-qb[7]
    co=A["solve"](M,[-w[7]*dr8*p(xa[7])for p in Ua])
    qb[7]+=dr8
    for k,j in enumerate(ii[8:]):qb[8+k]+=co[k]/w[j]
    for p in Ua:eq(sum(w[i]*p(xa[i])*v for i,v in zip(ii,qb)))
    full_out.append(qb)
    base_out.append(bf)

lf,hf=monic_div(X**4,arb_poly([eta*eta/q,s*eta/q,1]))
bb=nz(hf[1])
bg=r[1]/bb;ag=r[0]-bg*hf[0]
assert len(lf.coeffs())==3
pc=(G-X**4*bg-ag)
Q0,rr=monic_div(pc,arb_poly([eta*eta/q,s*eta/q,1]))
for z in rr:eq(z)
# Since the overlap has degree five, the hY^4 discrepancy is dependent
# on the h discrepancy, with no scalar-six term.
for k,j in enumerate(ii[8:]):
    z,K0=yy[j],g[j]
    ds=[tau,y,z];hh0=[o["gall"][6],o["gall"][7],K0]
    E=[[a*t**m-pe(p,t)for t,a in zip(ds,hh0)]for m,p in enumerate(rj)]
    mr=nz(det(E))
    ml,mh=(("-.07836","-.07835"),("-1.487","-1.486"),("-3.975","-3.973"))[k]
    assert B(ml)<mr<B(mh)
    d=A["solve"](E,[K0*pe(p,z)/o["lam"](z)-pe(q,z)for p,q in zip(U,jr)])
    aid=row([a-dot(d,[t**m for t in ds])for m,a in enumerate(o["sva"](z,K0))],ys0)+d
    raw=[eta*w[j]*u/nz(w[i])for u,i in zip(aid,[*range(8),j])]
    read=lambda f:dot(raw,[w[i]*f(yy[i],g[i])for i in [*range(8),j]])/(eta*w[j])
    for m,v in enumerate(o["sva"](z,K0)):eq(read(lambda t,g:t**m)-v)
    to6=pe(int0(r6),z)+K0*dot(r6,o["rat"](z))+dot(d,[pe(F6,t)for t in ds])
    eq(read(lambda t,g:t**6)-to6)
    for m,v in enumerate(o["mar"](z)):eq(read(lambda t,g:g*t**m)-K0*v)
    de=[dot(aid,[*f[:8],f[j]])-J(z)-v[8+k]for f,J,v in zip(high,JHi,full_out)]
    eq(ag*de[0]+bg*eta**4*de[2])
    h0,h1,z0,z1=(("-8.160","-8.158","3.297","3.298"),
                  ("-28.465","-28.464","14.534","14.535"),
                  ("1378.5","1378.6","240.08","240.10"))[k]
    assert B(h0)<de[0]<B(h1) and B(z0)<de[1]<B(z1)
print("All three physical ninth choices pay ten original low reads with live marked pivots and a live three-site old projection.")
print("Both independent h and scalar-six ninth mismatches are nonzero at all three; the paired hY^4 dependence is separately checked.")
print("Only a fixed-fixture obstruction in the projected restored frame. No conclusion after changing the actual head.")
