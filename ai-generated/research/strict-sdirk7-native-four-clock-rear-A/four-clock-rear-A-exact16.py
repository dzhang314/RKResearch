#!/usr/bin/env python3
"""Generate or exactly verify homogeneous degree-16 integer unit certificates."""
import sys,json
from argparse import ArgumentParser
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from time import monotonic
from math import lcm
from flint import fmpz_poly, fmpz_mat
sys.set_int_max_str_digits(2000000)
t=monotonic()
arg=ArgumentParser(description=__doc__)
arg.add_argument('research',type=Path)
arg.add_argument('--write',type=Path)
arg.add_argument('--read',type=Path)
arg.add_argument('--lean',type=Path)
args=arg.parse_args()
r=args.research.resolve()
record=json.loads(args.read.read_text()) if args.read else {}

loc=r/'strict-sdirk7-eight-real-four-clocks'/'check-four-clocks.py'
sp=spec_from_file_location('fc',loc);j=module_from_spec(sp);sys.modules[sp.name]=j;sp.loader.exec_module(j)
s=j.s;z,u,v=j.z,j.u,j.v
a,b,c,d=[s.Poly(j.D,v).nth(n) for n in (3,2,1,0)]
h0=s.Poly((49*a*d-4*b*c)/80,z,domain=s.ZZ)
h1=s.Poly((42*a*c-12*b*b)/80,z,domain=s.ZZ)
rr=7*a*(h0.as_expr())**2-3*b*h0.as_expr()*h1.as_expr()+c*(h1.as_expr())**2
f,=[s.Poly(f,z,domain=s.ZZ) for f,e in s.factor_list(rr,z)[1] if s.degree(f,z)==16]
L=int(f.LC()); assert L==157
def homo(poly,m):
    return fmpz_poly([int(poly.nth(k))*L**(m-k) if k<=m else int(poly.nth(k))//L**(k-m) for k in range(int(poly.degree())+1)])
F=homo(f,15); assert F.degree()==16 and F[16]==1
E=fmpz_poly
O=E();I=E([1]);Y=E([0,1])
def mul(x,y):return (x*y)%F
def powers(q,n):
    a=[I]
    for _ in range(n):a.append(mul(a[-1],q))
    return a
Z=powers(Y,16)
N=-homo(h0,9); B=homo(h1,9)
V=powers(N,9)
W=powers(B,9)

def data(h,dz,dv):
    p=s.Poly(h,u,z,v,domain=s.ZZ)
    assert p.degree(v)<=dv and p.degree(z)<=dz
    H=[O]*(int(p.degree(u))+1)
    vcols=[mul(V[i],W[dv-i]) for i in range(dv+1)]
    for (i,j,k),q in p.terms():
        H[i]=(H[i]+mul(Z[j],vcols[k])*(int(q)*L**(dz-j)))%F
    return H
def raw(f):
    H,K=j.profile(f,u),j.profile('A',v)
    U,V=j.adv(H),j.adv(K)
    T,L,M=j.cross(H,V),j.cross(H,V,1),j.cross(U,K,1)
    S0,S1,S2=[j.cross(H,K,i) for i in range(3)]
    return (5040*36*4*j.cross(U,V),5040**3*36*4**3*s.expand(S2*T*T-(L+M)*S1*T+L*M*S0))
def prem(a,b,n,m):
    A=list(a)+[O]*max(0,n+1-len(a))
    for k in range(n,m-1,-1):
        w=A[k]
        A=[mul(x,b[m]) for x in A]
        for j,c in enumerate(b):A[j+k-m]=(A[j+k-m]-mul(w,c))%F
        assert not A[k]
    return A[:m]
def digits(P):return max(len(str(abs(int(x)))) for x in P.coeffs())
def inv_norm(A,name,idx):
    print(name,'max coefficient digits',digits(A),flush=True)
    if idx in record:
        N,U=record[idx]
        S=E(U)
    else:
        M=fmpz_mat([[int(mul(A,Z[j])[i]) for j in range(16)] for i in range(16)])
        k=M.solve(fmpz_mat([[int(I[i])] for i in range(16)]))
        N=lcm(*(int(k[i,0].denominator) for i in range(16)))
        S=E([int(N*k[i,0]) for i in range(16)])
    assert N!=0 and mul(S,A)==E([N])
    print(name,'integer norm digits',len(str(N)),'inverse max digits',digits(S),'seconds',round(monotonic()-t,2),flush=True)
    return N,S
bn,Bi=inv_norm(B,'gap leader','gap')
Q,_=raw('Z')
ZQ,=data(Q,6,3)
qn,QI=inv_norm(ZQ,'front Z raw Q','frontZ')
q,p=raw('A')
Q,P=data(q,6,3),data(p,14,9)
assert len(Q)==4 and len(P)==10
A=prem(P,Q,9,3);B2=prem(Q,A,3,2)
c=(mul(A[2],mul(B2[0],B2[0]))-mul(A[1],mul(B2[0],B2[1]))+mul(A[0],mul(B2[1],B2[1])))%F
cn,ci=inv_norm(c,'front A pseudo-constant','frontA')
cv=lambda x:[int(k) for k in x.coeffs()]
emit=dict(lead=L,modulus=cv(F),gap=[bn,cv(Bi)],frontZ=[qn,cv(QI)],frontA=[cn,cv(ci)])
if args.read:assert emit==record
if args.write:args.write.write_text(json.dumps(emit,separators=(',',':'))+'\n')
if args.lean:
    out="""module
public import SDIRKSevenFourClockRearA16Program

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

"""
    for title,idx in [('Gap','gap'),('Z','frontZ'),('A','frontA')]:
        n,coeff=emit[idx]
        entries=','.join(map(str,coeff))
        out+=f'def rearA16Norm{title} : Int := "{n}".toInt?.getD 0\n'
        out+=f'def rearA16Weight{title} : RAZ := rearA16Load "{entries}"\n\n'
    args.lean.write_text(out+'end RKResearch.Certified.MixedResidue.AAFour\nend\n')
