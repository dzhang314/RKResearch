#!/usr/bin/env python3
"""Generate/check an exact 18-dimensional integral adjugate-style G certificate."""
from argparse import ArgumentParser
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from math import lcm
from time import monotonic
import sys,json
from flint import fmpz_mat

sys.set_int_max_str_digits(200000)
ap=ArgumentParser(description=__doc__)
ap.add_argument('research',type=Path)
ap.add_argument('--write',type=Path)
ap.add_argument('--read',type=Path)
ap.add_argument('--lean',type=Path)
args=ap.parse_args()
t=monotonic()
f=args.research.resolve()/'strict-sdirk7-eight-real-four-clocks'/'check-four-clocks.py'
sp=spec_from_file_location('fcg',f); j=module_from_spec(sp);sys.modules[sp.name]=j;sp.loader.exec_module(j)
s=j.s;u,z,v=j.u,j.z,j.v
load=-8
D=s.Poly(j.D,z,v,domain=s.ZZ)
assert D.degree(z)==6 and D.coeff_monomial(z**6)==load
V=(0,1,0)
Vi=[[1,0,0],[0,1,0],[0,0,1]]
def core(vv):
    r=list(vv)
    n=len(r)
    for k in range(n-1,2,-1):
        c=r[k];r[k-1]+=4*c;r[k-2]+=c;r[k-3]-=2*c
    return (r+[0]*3)[:3]
assert core([0,0,0,1])==[-2,1,4]
def vmul(x,y):
    return core([x[0]*y[0],x[1]*y[0]+x[0]*y[1],
        x[0]*y[2]+x[1]*y[1]+x[2]*y[0],x[1]*y[2]+x[2]*y[1],x[2]*y[2]])
Rel=[list((0,0,0)) for i in range(6)]
for (k,i),c in D.terms():
    if k==6:continue
    for h,w in enumerate(core([0]*i+[1])):
        Rel[k][h]-=int(c)*load**(5-k)*w
assert [[c%13 for c in w] for w in Rel]==[[7,11,3],[0,10,9],[11,4,4],[9,1,7],[1,1,2],[10,5,0]]
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
zero=(0,)*18;one=(1,)+(0,)*17
def cut(A):
    A=[list(x) for x in A]
    for k in range(len(A)-1,5,-1):
        if not any(A[k]):continue
        for j,h in enumerate(Rel):
            r=A[k-6+j]
            A[k-6+j]=[x+y for x,y in zip(r,vmul(A[k],h))]
    a=A[:6]+[[0]*3]*(max(0,6-len(A)))
    return tuple(y for x in a for y in x)
def mul(a,b):
    r=[[0]*3 for _ in range(11)]
    for i in range(6):
        x=a[3*i:3*i+3]
        if not any(x):continue
        for j in range(6):
            y=b[j*3:j*3+3]
            if any(y):r[i+j]=[c+d for c,d in zip(r[i+j],vmul(x,y))]
    return cut(r)
def Vpower(n):
    return core([0]*n+[1])
def columns(P,d):
    f=s.Poly(P,u,z,v,domain=s.QQ)
    H=[[[0]*3 for _ in range(d+1)] for k in range(int(f.degree(u))+1)]
    assert f.degree(z)<=d
    for (k,i,l),c in f.terms():
        assert c.q==1
        for a,q in enumerate(Vpower(l)):
            H[k][i][a]+=int(c)*load**(d-i)*q
    return [cut(w) for w in H]
def prem(A,B,n,m):
    C=list(A)+[zero]*max(0,n+1-len(A))
    d=B[m]
    for i in range(n,m-1,-1):
        e=C[i]
        C=[mul(d,c) for c in C]
        for j,b in enumerate(B):
            C[j+i-m]=sub(C[j+i-m],mul(e,b))
        assert C[i]==zero
    return C[:m]
H,G=j.profile('A',u),(1+v,-2-v,s.Integer(1))
F,K=j.adv(H),j.adv(G)
T,L0,M0=j.cross(H,K),j.cross(H,K,1),j.cross(F,G,1)
S0,S1,S2=(j.cross(H,G,i) for i in range(3))
Q=5040*36*4*j.cross(F,K)
P=5040**3*36*4**3*s.expand(S2*T*T-(L0+M0)*S1*T+L0*M0*S0)
q,p=columns(Q,6),columns(P,14)
assert len(q)==4 and len(p)==10
A=prem(p,q,9,3);B=prem(q,A,3,2)
a0,a1,a2=A;b0,b1=B
C=add(sub(mul(a2,mul(b0,b0)),mul(a1,mul(b0,b1))),mul(a0,mul(b1,b1)))
print('fixed raw pseudo-constant max digits',max(len(str(abs(i))) for i in C),flush=True)
if args.read:
    data=json.loads(args.read.read_text())
    n=int(data['norm'])
    W=tuple(k for mi in data['inverse'] for k in mi)
else:
    basis=[(0,)*i+(1,)+(0,)*(17-i) for i in range(18)]
    mat=fmpz_mat(list(map(list,zip(*(mul(C,a) for a in basis)))))
    x=mat.solve(fmpz_mat([[c] for c in one]))
    n=lcm(*(int(x[i,0].denominator) for i in range(18)))
    W=tuple(int(c) for c in (n*x[i,0] for i in range(18)))
    data=dict(lead=load,relation=Rel,norm=n,inverse=[list(W[3*i:3*i+3]) for i in range(6)])
assert n!=0 and data['relation']==Rel and data['lead']==load
assert mul(W,C)==(n,)+(0,)*17
print('exact integer inverse norm digits',len(str(n)),'cert seconds',round(monotonic()-t,2),flush=True)
if args.write:args.write.write_text(json.dumps(data,separators=(',',':'))+'\n')
if args.lean:
    vals=';'.join(','.join(str(n) for n in col) for col in data['inverse'])
    args.lean.write_text('''module
public import SDIRKSevenFourClockFinalGProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

def fourGUnitNorm : Int := "'''+str(n)+'''".toInt?.getD 0
def fourGUnitInverse : GZVec := fourGLoad "'''+vals+'''"

end RKResearch.Certified.MixedResidue.AAFour
end
''')
