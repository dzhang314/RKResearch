#!/usr/bin/env python3
"""Whole rank-18 literal G exclusion; division-free u-pseudo-contact."""
from argparse import ArgumentParser
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from time import monotonic
import sys,json
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx

p=ArgumentParser(description=__doc__)
p.add_argument('research',type=Path)
p.add_argument('--write',type=Path)
p.add_argument('--read',type=Path)
args=p.parse_args()
path=args.research.resolve()/'strict-sdirk7-eight-real-four-clocks'/'check-four-clocks.py'
spec=spec_from_file_location('fc',path); j=module_from_spec(spec);sys.modules[spec.name]=j;spec.loader.exec_module(j)
s=j.s;z,u,v=j.z,j.u,j.v
p=13; L=-8
base=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([2,-1,-4,1]),var='v')
S=fq_default_poly_ctx(base)
Y=S.gen()
V=base.gen()
invL=pow(L,-1,p)
def GF(n):return base(int(n)%p)
def bind(poly,mod=None):
    f=s.Poly(poly,u,z,v,domain=s.QQ)
    a=[S.zero() for _ in range(int(f.degree(u))+1)]
    for (k,i,l),q in f.terms():
        nn=int(q.p)*pow(int(q.q),-1,p)*pow(invL,i,p)%p
        a[k]+=S([GF(nn)*V**l])*Y**i
    if mod is not None:a=[w%mod for w in a]
    return a
D,=bind(j.D)
M=D*GF(L**5)
assert M.degree()==6 and M.leading_coefficient()==1
assert M==bind(j.D)[0]*GF(L**5)
Fac=M.factor()
assert Fac[0]==1 and all(m==1 for f,m in Fac[1])
print('j cubic field; D transformed by Y=-8z',sorted(f.degree() for f,m in Fac[1]),flush=True)
def mult(a,b):return a*b%M

def prem(A,B,n,m):
    C=list(A)
    if len(C)<n+1:C+=[S.zero()]*(n+1-len(C))
    assert len(B)==m+1
    d=B[m]
    for i in range(n,m-1,-1):
        e=C[i]
        C=[mult(c,d) for c in C]
        for j,b in enumerate(B):
            C[j+i-m]=(C[j+i-m]-mult(e,b))%M
        assert not C[i]
    return C[:m]
H,G=j.profile('A',u),(1+v,-2-v,s.Integer(1))
F,K=j.adv(H),j.adv(G)
T,L0,M0=j.cross(H,K),j.cross(H,K,1),j.cross(F,G,1)
S0,S1,S2=(j.cross(H,G,i) for i in range(3))
Q=5040*36*4*j.cross(F,K)
P=5040**3*36*4**3*s.expand(S2*T**2-(L0+M0)*S1*T+L0*M0*S0)
q=bind(Q,M); r=bind(P,M)
assert len(q)==4 and len(r)==10
A=prem(r,q,9,3); b=prem(q,A,3,2)
a0,a1,a2=A
b0,b1=b
C=(mult(a2,mult(b0,b0))-mult(a1,mult(b0,b1))+mult(a0,mult(b1,b1)))%M
def chk(f):
    g,a,b=f.xgcd(M)
    assert g==1 and a*f+b*M==1
    return a%M
print('leaders q3/A2/B1 gcd degrees',[f.gcd(M).degree() for f in [q[-1],a2,b1]],flush=True)
inv=chk(C)
print('literal division-free constant is a whole rank-18 unit; inverse degree',inv.degree(),flush=True)
def dump(w):
    return [[int(t) for t in w[i].to_list()] for i in range(w.degree()+1)]
result=dict(prime=p,scale=-8,scaleInv=invL,residueRelation=dump(-M+Y**6),inverse=dump(inv))
assert mult(inv,C)==1
if args.read:assert result==json.loads(args.read.read_text())
if args.write:args.write.write_text(json.dumps(result,separators=(',',':'))+'\n')
