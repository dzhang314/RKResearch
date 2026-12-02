#!/usr/bin/env python3
"""The two exact scalar/H determinant minors are coprime."""
from functools import reduce
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from operator import mul
from pathlib import Path

D=Path(__file__).resolve().parents[1]/"dirk14-affine-p-raw-helper-inlet"
m=D/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="1bb3901a1cc6408c5758337c5d6c684a32f314dbc528de37bf7ca36c05841ec8"
for s in m.read_text().splitlines():
    h,p=s.split(maxsplit=1)
    assert sha256((D/p).read_bytes()).hexdigest()==h
spec=spec_from_file_location("raw_inlet",D/"replay.py")
mod=module_from_spec(spec)
spec.loader.exec_module(mod)
E,n,R,symbols,Poly=[getattr(mod,k) for k in ("E","n","R","symbols","Poly")]
K=mod.fixture()

X,T=symbols("X T")
S=E.poly_ring(T)
t=S.gens[0]
XX=Poly(X,X,domain=S)
def con(a): return Poly.from_dict({(0,):a},X,domain=S)
def ground(a): return S.ring.ground_new(n(a))
labels=[S.zero,t,t*K.r,t*K.u,t*K.z,t*K.v,S.one,ground(R(2,3)),ground(R(1,3))]
factors=[XX-con(a) for a in labels]
def Prod(fs): return reduce(mul,fs,con(S.one))
B=Prod(factors)
Pr=Prod(f for i,f in enumerate(factors) if i!=2)
Pu=Prod(f for i,f in enumerate(factors) if i!=3)
assert (B.degree(),Pr.degree(),Pu.degree())==(9,8,8)
assert Pr*factors[2]==Pu*factors[3]==B
def Int(f,k):
    return sum((c/ground(j[0]+k+1) for j,c in f.rep.to_dict().items()),S.zero)
A=[[Int(B,j+k) for j in range(3)] for k in range(3)]
Dr=(K.r-K.w)*K.hr/K.r
Du=(K.u-K.w)*K.hu/K.u
assert Dr and Du
d=[Int(Pr,j)*Dr-Int(Pu,j)*Du for j in range(3)]
def det(M):
    return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])
            -M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
            +M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
p,q=[Poly.from_dict(det(M).to_dict(),T,domain=E) for M in [A,[*A[:2],d]]]
assert p.degree()==15 and q.degree()==12
assert p.gcd(q).is_one
print("The degree-15 scalar minor and degree-12 true singleton H minor have gcd 1 in the identified sextic field.")
print("No simultaneous scalar/H attachment in the stated fixed old-scale and fixed early-geometry chart.")
