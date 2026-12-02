#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import arb_poly

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-exterior-eight"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="67dd2a68090dc0b88706914d7ab1095bb98fbbf9b5a7a889295d8cfba9b9c0e2"
for line in M0.read_text().splitlines():
    h0,f0=line.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    P=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
for n0 in ("B","I","Z","low","nz","der","pe","pd","pp","psub","pm","int0","psum","hull","jacs","norms","eq",
           "t6","tau","d7","eta","a","b","o","A"):
    globals()[n0]=P[n0]
pai=A["pai"];H,S=A["H"],A["S"]

# Verify the undivided system and all polynomial cancellations symbolically.
import sympy as sp
Zd,Ld,Vd,A0,t,d,M,C0,C1,C2=sp.symbols("Z L V A t d M C0 C1 C2")
fs=[Zd*c+Ld*t**j*M for j,c in enumerate((C0,C1,C2))]
E0=Zd*Vd+A0*t*t*d*d
Dfull=fs[1]*E0-fs[2]*A0*t*d*d
Delta=fs[1]*Vd+A0*t*d*d*(t*C1-C2)
Sn=-fs[0]*Vd+A0*d*d*(C2-t*t*C0)
Qn=A0*d*d*(t*C0-C1)
for F0 in (Dfull-Zd*Delta,
           -fs[0]*E0+fs[2]*A0*d*d-Zd*Sn,
           A0*d*d*(t*fs[0]-fs[1])-Zd*Qn,
           fs[0]*Delta+fs[1]*Sn+fs[2]*Qn,
           A0*t*d*d*Sn+E0*Qn+A0*d*d*Delta,
           Delta+t*Sn+t*t*Qn-Zd*Vd*(C1-t*C0)):
    assert sp.expand(F0)==0
zb,ze,lb,le=sp.symbols("zb ze lb le")
assert all(sp.Poly(v.subs({Zd:zb-ze*d,Ld:lb-le*d}),d).degree()<=2 for v in (Delta,Sn,Qn))
print("Symbolic exact degree-two Cramer cancellation and canceled seventh height ratio, including the undivided polar case.")

def lin_seven(t,tt):
    ys,gs,rows,ps,Q2,rj,jr,Ue,p,F6,_,_,rem,d6=low(t)
    rho=rj[1][5]/nz(rj[0][5])
    e=der(p);L5=F6[1:];u2=Ue[2]
    U=pe(Ue,tt);pr=pe(p,tt);e0=pe(e,tt)
    A=(tt-rho)*pr-e0*U
    z=[pr,-e0];ll=[U,-(tt-rho)]
    V=u2*pe(L5,tt)
    cc=[]
    for k in range(3):
        m=[Z]*k+[I]
        P=[pp(m,p0)for p0 in ps[:5]]
        qa=pp(m,ps[5]);P.append(pd(qa,L5)[1]if len(qa)>=len(L5)else qa)
        qb=pp(m,Q2)
        Qm=[pp(m,H),pp(m,S),pd(qb,L5)[1]if len(qb)>=len(L5)else qb]
        um=[psub(q,psum(pm(p,a)for p,a in zip(P,r)))for q,r in zip(Qm,rj)]
        cc.append(pe(um[2],tt)-rho*pe(um[1],tt)-tt**(k+1)*U)
    c0,c1,c2=cc
    fm=[pai(pm(z,v),pm(ll,tt**j*pe(int0(p),tt)))for j,v in enumerate(cc)]
    dl=pai(pm(fm[1],V),[Z,Z,A*tt*(tt*c1-c2)])
    sn=pai(pm(fm[0],-V),[Z,Z,A*(c2-tt*tt*c0)])
    qn=[Z,Z,A*(tt*c0-c1)]
    g_ratio=pm(ll,V*(c1-tt*c0))
    qold=pai(pm(z,V),[Z,Z,A*tt*tt])
    ret=dict(A=A,z=z,l=ll,Delta=dl,S=sn,Q=qn,ratio=g_ratio,E=qold,cc=cc,
             fs=fm,V=V,ys=ys,gs=gs,rows=rows,ps=ps,Q2=Q2,rj=rj,jr=jr,
             rho=rho,c=nz(pe(Ue,rho)),F6=F6,L5=L5,Ue=Ue)
    return ret

def scale_poly(v,tt,Q4):
    xs=[*v["ys"][1:],tt]
    dg=der(hull(xs))
    pc=[]
    for x,g in zip(xs[:-1],v["gs"][1:]):
        pc.append(pm(pai(pai(v["Delta"],pm(v["S"],x)),pm(v["Q"],x*x)),x/(g*pe(dg,x))))
    pc.append(pm(v["ratio"],tt/pe(dg,tt)))
    pol=[pm(psum(pm(c,x**j)for c,x in zip(pc,xs)),Q4[j])for j in range(5)]
    assert len(pol)==5 and all(len(p)<=3 for p in pol)
    return pol

def adapt_Q4(a,b):
    js=[arb_poly(p)for p in jacs]
    K0=[(p(a)*js[6](b)-p(b)*js[6](a))/s0 for p,s0 in zip(js,norms)]
    eq(K0[5]);eq(K0[6])
    R0=sum((p*d for p,d in zip(js,K0[:5])),start=arb_poly([Z]))
    assert R0.degree()==4
    return R0.coeffs()

L0=lin_seven(t6,tau)
D0=nz(pe(L0["Delta"],d7))
eq(pe(L0["S"],d7)-o["s"]*D0)
eq(pe(L0["Q"],d7)-o["q"]*D0)
g7=pe(L0["z"],d7)/pe(L0["l"],d7)
eq(pe(L0["ratio"],d7)-D0*o["lam"](tau)/g7)
poly=scale_poly(L0,tau,adapt_Q4(a,b))
def evd(poly,e):
    return [sum(p[j]*e**k for k,p in enumerate(poly)if j<len(p))for j in range(3)]
w0=evd(poly,eta)
eq(pe(w0,d7));nz(w0[2]);nz(pe(der(w0),d7))

assert B("3.914e6")<w0[2]<B("3.916e6") and B("4.0285e7")<D0<B("4.0288e7")
print("The actual exterior-eight cofactor and original scale zero replay in bidegree at most (4,2), with live scalar self derivative.")
print("Only a conditional seventh and scalar reconstruction; the next original physical rows remain separate.")
