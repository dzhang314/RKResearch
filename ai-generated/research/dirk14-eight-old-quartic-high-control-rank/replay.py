#!/usr/bin/env python3
"""Outward derivative rank on the actual moved scalar/eighth root."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from sympy import Rational as Q
from circuit import circuit, var, mat, B, nz, ctx, jc

R=Path(__file__).resolve().parents[1]
P=R/"dirk14-eight-old-quartic-moving-scalar-eight"
pin=P/"SHA256SUMS"
assert sha256(pin.read_bytes()).hexdigest()=="7a3e5db8d0523e6fc5ec9a064b054a7c1d504cef247b38782a952df61b3c091d"
for ln in pin.read_text().splitlines():
    h,f=ln.split(maxsplit=1)
    assert sha256((P/f).read_bytes()).hexdigest()==h
spec=spec_from_file_location("fixed_old",P/"replay.py")
A=module_from_spec(spec)
spec.loader.exec_module(A)
L=A.late
f,h,z,e,a,fill,*_=A.joined()
# The previous existence certificate does not need these extra orientation
# digits. Narrow its same unique negative s before using finer outer signs.
old_s,old_a,ax,bx,*bank=f.data
r0=Q(249,1000)
a0=L.b("1/2")-L.b(Q(1,8)-Q(3,2)*(Q(1,2)-r0)**2).sqrt()
G=L.Poly([L.b(v) for v in jc])
rho=a0**4*(2*a0*a0-7*a0+7)/(7*a0*a0-7*a0+2)
dif=L.Poly([G[k]*(a0**k-rho) for k in range(7)])
s0=L.old.root(dif,"-.259","-.258",111)
assert old_s.lower()<s0.lower() and s0.upper()<old_s.upper()
f=L.Frame((s0,a0,1-a0*s0,1-s0,*bank))

def point(q,nd1,nd2):
    h=L.M.moving(L.b(q))
    p,r=f.scalar(h)
    e=L.old.root(p,*L.ET,nd1)
    al,ll,site,E=f.attach(h,e,r)
    t=L.old.root(ll,*L.FT[2],nd2)
    return e,t,f.gate(h,e,al,ll,E,t)[0]
lo,hi=map(Q,L.ZT)
for _ in range(132):
    q=(lo+hi)/2
    v=L.sign(point(q,72,56)[2])
    assert v
    if v<0:lo=q
    else:hi=q
assert L.sign(point(lo,72,56)[2])==-1 and L.sign(point(hi,72,56)[2])==1
Z=L.b(lo).union(L.b(hi))
assert z.lower()<Z.lower() and Z.upper()<z.upper()
h,hm=L.M.moving(Z),L.M.moving(Z.mid())
p,r=f.scalar(h);pm,rm=f.scalar(hm)
em=L.old.root(pm,*L.ET,69)
eta=L.nutube(p,em,L.ET,"1e-28")
assert e.lower()<eta.lower() and eta.upper()<e.upper()
al,ll,site,E=f.attach(h,eta,r)
_,lm,_,_=f.attach(hm,em,rm)
w=L.nutube(ll,L.old.root(lm,*L.FT[2],50),L.FT[2],"1e-23")
assert fill[2].lower()<w.lower() and w.upper()<fill[2].upper()
for z0 in (lo,hi):
    E1,W1,_=point(z0,72,56)
    assert eta.lower()<E1.lower() and E1.upper()<eta.upper()
    assert w.lower()<W1.lower() and W1.upper()<w.upper()

box=[L.b("249/1000"),L.b("3/2"),f.data[0],Z,eta,w]
C=circuit(*(var(x,k) for k,x in enumerate(box)))
assert all(0 in v.v for v in C.low)
DL=mat([v.ds[2:] for v in C.low])
DC=mat([v.ds[:2] for v in C.low])
det=nz(DL.det())
P=DL.solve(-DC)
H=mat([v.ds[:2] for v in C.high])+mat([v.ds[2:] for v in C.high])*P
print("lower determinant",det.str(12))
print("true regular ninth tangent",*(v.str(12) for v in H))
print("true determinant",nz(H.det()).str(12))
print("current mismatches",*(nz(v.v).str(12) for v in C.high))
print("forced physical ninth clock and amplitude:",C.tx.v.str(12), C.h9.v.str(12))
