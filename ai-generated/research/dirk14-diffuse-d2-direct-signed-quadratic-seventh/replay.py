#!/usr/bin/env python3
from contextlib import redirect_stdout
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-double-echo-level"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="844ddeea0e3db36ba21c319a2a2134f80aa3f3c2a1c74bfad5ede32b0b8b31c6"
for line in M.read_text().splitlines():
    h,f=line.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as out:
    L=runpy.run_path(str(D/"replay.py"))
assert out.getvalue()==(D/"expected.txt").read_text()
v=L["v"]
K=v["K"];k=v["elt"];ev=v["ev"];wb=L["wb"];B=L["B"]
Y,r0,r1,r2,F6,Ue,p,ell,ca,rho,kap=L["t"],L["r0"],L["r1"],L["r2"],L["F6"],L["Ue"],L["J"],L["ell"],L["ca"],L["rh0"],L["kap"]
z6,g6=L["z6"],L["g0"]
Q2=L["Q2"]
H,S=v["H"],v["S0"]
zs=Y.exquo(Y)
def con(a):return v["pol"](K.to_sympy(a))
def nz(a):
    assert 0 not in wb(a),a
    return a
L5=F6.exquo(Y)
q2=nz(k(Ue.nth(2)))
assert all(p.degree()<=2 for p in v["ps"][:5])
rj=[r0,r1,r2];jr=list(map(lambda p:p.integrate(),rj))
t0=k(4)

def controls(t,d):
    nz(ev(F6,t));nz(ev(L["Dz"],t))
    u=ev(Ue,t)
    z=nz((ev(p,t)-d*ev(L["e"],t))/nz(u-d*(t-rho)))
    E=u*z-ev(p,t)
    de=nz((t-rho)*z-ev(L["e"],t))
    assert E==d*de
    pivot=nz(z*q2*ev(L5,t)+d*d*de*t*t)
    qbase=-(d*d*de)/pivot
    def datum(s):
        q=qbase*(K.one+s*t)
        lam=zs+Y.mul_ground(s)+(Y*Y).mul_ground(q)
        P=[lam*p for p in v["ps"][:5]]+[(lam*v["ps"][5]).rem(L5)]
        Q=[lam*H,lam*S,(lam*Q2).rem(L5)]
        U=[z-sum((p.mul_ground(k(r.nth(j)))for j,p in enumerate(P)),Y-Y)
           for z,r in zip(Q,rj)]
        r=z*ev(U[2]-U[1].mul_ground(rho)-(lam*Ue).mul_ground(t),t)+ev(lam,t)*ev(p.integrate(),t)
        return r,q,lam,P,Q,U
    h0,*_=datum(K.zero);h1,*_=datum(K.one)
    s=-h0/nz(h1-h0)
    rr,q,lam,P,Q,U=datum(s)
    assert not rr
    # Polynomial degree-five defect ties to original same five physical values.
    err=(U[2]-U[1].mul_ground(rho)).mul_ground(kap)-(Y-con(k(ell.nth(0))))*lam*Ue+U[0].mul_ground(ca)
    assert err==-L5.mul_ground(q*q2)
    ly=nz(ev(lam,t))
    A=[z*ev(u,t)/ly-ev(p,t)for u,p in zip(U,jr)]
    be=A[2]-rho*A[1]
    assert be==t*E
    assert d*d*de*ly==-z*q*q2*ev(L5,t)
    assert all(a==d*(z*t**j-ev(r,t))for j,(a,r)in enumerate(zip(A,rj)))
    return s,q,lam,P,Q,z
s0,q0,L0,_,_,g0=controls(t0,K.zero)
assert not q0
assert s0==ev(L["C"],t0)/nz(ev(L["Dz"],t0))
assert g0==ev(p,t0)/nz(ev(Ue,t0))
print("Exact original quadratic-cofactor mixed defect and rational live seventh self, recovering the affine echo at zero.")
d=k(Q(1,1000));s,q,lam,P,Qb,z=controls(t0,d)
nz(q);nz(s*(s*s-2*q))
assert lam.degree()==2 and all(q.degree()<=4 for q in (*P,*Qb))
for t in [*z6,t0]:nz(ev(lam,t))
Y7=[*z6,t0];G7=[*g6,z]
val=lambda j,t,k:t**(j+1)/k0(j+1)+k*ev(P[j],t)/ev(lam,t)
k0=v["elt"]
row7=v["row"](z6,[val(j,t0,z)-d*t0**j for j in range(6)])+[d]
A7=[*v["A"][:6],row7]
F6r=Y**6-F6
Jr=F6r.integrate()
PP=sum((p.mul_ground(k(F6r.nth(j)))for j,p in enumerate(P)),Y-Y)
w=[k(j*(-1)**j)for j in range(1,8)]
raw=[[w[i]*u/w[j]for j,u in enumerate(r)]+[K.zero]*(6-i)for i,r in enumerate(A7)]
for i,(a,t,g) in enumerate(zip(raw,Y7,G7)):
    assert all(not x for x in a[i+1:])
    for j in range(6):
        assert v["dot"](a,[w0*t0**j for w0,t0 in zip(w,Y7)])==w[i]*val(j,t,g)
    high=ev(Jr,t)+g*ev(PP,t)/ev(lam,t)+(d*ev(F6,t)if i==6 else K.zero)
    assert v["dot"](a,[w0*t**6 for w0,t in zip(w,Y7)])==w[i]*high
    for j,p in enumerate(Qb):
        assert v["dot"](a,[w0*g0*y**j for w0,g0,y in zip(w,G7,Y7)])==w[i]*g*ev(p,t)/ev(lam,t)
assert raw[-1][-1]==d
print("Seven actual signed raw rows, all 49 scalar and 21 marked comparisons, nonzero live quadratic and physical seventh self.")
print("Local signed weights only. No scalar attachment or full ordinary-order claim.")
