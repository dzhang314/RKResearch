#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
from sys import argv

root = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parents[1]
def source(name, digest):
    dep = root / ("dirk14-three-copy-" + name)
    m = (dep / "SHA256SUMS").read_bytes()
    assert sha256(m).hexdigest() == digest
    for line in m.decode().splitlines():
        h,n=line.split()
        assert sha256((dep/n).read_bytes()).hexdigest()==h
    p=dep/"replay.py"
    return p.read_text(), str(p)

gv_raw, gv_file=source("diffuse-generic-regular-sixth-cap",
                       "6f853dde3338bb10305ef870b68ed036dd3a1e8451c3728aba995e7dccd5d9a2")

head=gv_raw.split("xx=xs+[v]",1)[0]
exec(compile(head,gv_file,"exec"))

def normalized(P):
    return P/P.leading_coefficient()
def factors(P):
    return [(normalized(f),e) for f,e in P.factor()[1]]
def lcm_den(e):
    return e.a.d*e.b.d/e.a.d.gcd(e.b.d)
def pair(e):
    d=lcm_den(e)
    return e.a.n*(d/e.a.d),e.b.n*(d/e.b.d)
def cross(A0,B0):
    a0,a1=pair(A0)
    b0,b1=pair(B0)
    return a0*b1-a1*b0
def norm(e):
    return e.a*(e.a-e.b*l)+c*e.b*e.b
def only(P,Q):
    return all(not divmod(Q,F)[1] for F,m in factors(P))
def common_resultant(P,Q,idx):
    return P.resultant(Q,idx)
def subs_coeff(P,i,x):
    n=Z
    for ex,a0 in P.to_dict().items():
        ex1=tuple(h if j!=i else 0 for j,h in enumerate(ex))
        n+=K(ctx.from_dict({ex1:a0}))*x**ex[i]
    return n
def specialize(P,i,x):
    P=K(P)
    return subs_coeff(P.n,i,x)/subs_coeff(P.d,i,x)
def divs(P,Q):
    return not divmod(Q,P)[1]

fv=val(F4,v);pv=val(p,v)
b2=val(B2,v)/fv
b1=val(SC(p),v)-val(m0,v)+val(J(F4),v)/fv-b2*pv
j=val(J0,v)/v**3
s=g*val(S0,v)/v
d=g*(b1+2*b2*gv)/v
V7,=[f for f,m in factors(lcm_den(v)) if f.total_degree()==7]
jn=[f for f,m in factors(norm(j).n) if f.total_degree()==7]
sn=[f for f,m in factors(norm(s).n) if f.total_degree()==7]
C7,=[f for f in jn if f in sn]
J7,=[f for f in jn if f not in sn]
R9,=[f for f,m in factors(norm(s).n) if f.total_degree()==9]
D10=(pr**3*(pr-2)*(pu-1)+(12*pr*pt-6*pt)*(pu-pr))
phys=pr*pt*pu*(pr-1)*(pu-1)*(pr-pu)*D10*V7
for e in (j,s,d):
    assert only(lcm_den(e),phys)
    assert only(norm(e).d,phys)
assert divs(C7,cross(j,d)) and divs(C7,cross(s,d))
print("At the actual common seventh-degree pole, either nonzero comparison pair forces the signed discriminant to vanish.")

Jc=pair(j); Sc=pair(s); Dc=pair(d)
rs=[C7.resultant(x,2) for x in Jc+Sc]
res=rs[0].gcd(rs[1]).gcd(rs[2]).gcd(rs[3])
L1=pr-6*pt;L2=pr**2-6*pt;L3=pr**3-6*pt
T=pr**4+18*pr**3*pt-48*pr**2*pt+18*pr*pt+36*pt**2
U=pr**4+54*pr**3*pt-120*pr**2*pt+54*pr*pt+36*pt**2
assert only(res,pr*(pr-1)*L1*L2*L3*T*U)
assert only(U.resultant(C7,1).gcd(U.resultant(Jc[0],1)),pr*(pr-1)*pu)
W=pr*pu-fmpq(2,3)*pu**2-2*pr+pu
assert only(T.resultant(C7,1),pr*(pr-1)*W)
rsub=K(pu)*(2*K(pu)-3)/(3*(K(pu)-2))
P,Q=[specialize(x,0,rsub).n for x in (T,C7)]
F=P.gcd(Q)
L=pt*(pu-2)**3+pu**4/27-pu**3/18
assert normalized(F)==normalized(L)
remres=(P/F).resultant(Q/F,1)
assert only(remres,pu*(pu-1)*(pu-2)*(2*pu-3)*(pu-3)*(pu**2-3*pu+3))
assert rsub.n.subs({2:fmpq(3,2)})==0
assert (rsub-K(pu)).n.subs({2:3})==0
for x in Dc:
    assert divs(L,specialize(x,0,rsub).n)
print("Both original comparison pairs zero: the two exact resultant branches force both signed-discriminant coefficients to vanish.")
