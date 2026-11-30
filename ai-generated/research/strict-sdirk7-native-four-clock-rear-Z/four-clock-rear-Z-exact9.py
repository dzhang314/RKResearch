#!/usr/bin/env python3
"""Direct exact rank-nine integer certificate for the live rear-Z class."""
import sys,json
from pathlib import Path
from importlib.util import module_from_spec,spec_from_file_location
from time import monotonic
from math import lcm
from argparse import ArgumentParser
from flint import fmpz_poly as P, fmpz_mat
sys.set_int_max_str_digits(2000000)
t0=monotonic()
a=ArgumentParser(description=__doc__)
a.add_argument('research',type=Path)
a.add_argument('--read',type=Path)
a.add_argument('--write',type=Path)
a.add_argument('--lean',type=Path)
args=a.parse_args()
file=args.research.resolve()/'strict-sdirk7-eight-real-four-clocks'/'check-four-clocks.py'
sp=spec_from_file_location('fc',file);j=module_from_spec(sp);sys.modules[sp.name]=j;sp.loader.exec_module(j)
s=j.s;z,u,v=j.z,j.u,j.v
a,b,c,d=[s.Poly(j.D,v).nth(i) for i in (3,2,1,0)]
E=j.d2('Z')
G=s.Poly((a*d-(b+2*a)*(4*a+2*b+c))/80,z,domain=s.ZZ)
assert s.expand(a*j.D-(a*v+b+2*a)*E-80*G.as_expr())==0
L=int(G.LC()); assert L==83 and G.degree()==9
M=P([int(G.nth(k))*L**(8-k) for k in range(9)]+[1])
I=P([1]); O=P(); R=P([0,1])
def mul(x,y):return (x*y)%M
Y=[I]
for _ in range(14):Y.append(mul(Y[-1],R))
H,B=j.profile('A',u),j.profile('Z',v)
assert all(v not in s.sympify(h).free_symbols for h in B)
F,U=j.adv(H),j.adv(B)
T,L0,M0=j.cross(H,U),j.cross(H,U,1),j.cross(F,B,1)
S0,S1,S2=(j.cross(H,B,i) for i in range(3))
q=5040*36*4*j.cross(F,U)
p=5040**3*36*4**3*s.expand(S2*T*T-(L0+M0)*S1*T+L0*M0*S0)
def bind(t,degree_u,degree_z):
    x=s.Poly(t,u,z,domain=s.ZZ)
    assert x.degree(u)==degree_u and x.degree(z)<=degree_z
    a=[O]*(degree_u+1)
    for (i,k),c in x.terms():a[i]=(a[i]+Y[k]*(int(c)*L**(degree_z-k)))%M
    return a
Q,P_=bind(q,3,6),bind(p,9,14)
def prem(a,b,n,m):
    x=list(a)+[O]*max(0,n+1-len(a))
    for k in range(n,m-1,-1):
        lc=x[k]
        x=[mul(t,b[m]) for t in x]
        for i,z in enumerate(b):x[i+k-m]=(x[i+k-m]-mul(z,lc))%M
        assert not x[k]
    return x[:m]
A=prem(P_,Q,9,3);B=prem(Q,A,3,2)
a0,a1,a2=A;b0,b1=B
C=(mul(a2,mul(b0,b0))-mul(a1,mul(b0,b1))+mul(a0,mul(b1,b1)))%M
if args.read:
    cs=json.loads(args.read.read_text())
    n=cs['norm']
    W=P(cs['weight'])
else:
    m=fmpz_mat([[int(mul(C,Y[j])[i]) for j in range(9)] for i in range(9)])
    k=m.solve(fmpz_mat([[int(I[i])] for i in range(9)]))
    n=lcm(*(int(k[i,0].denominator) for i in range(9)))
    W=P([int(n*k[i,0]) for i in range(9)])
assert n!=0 and mul(W,C)==P([n])
cv=lambda q:[int(c) for c in q.coeffs()]
out=dict(lead=L,modulus=cv(M),norm=n,weight=cv(W))
if args.read:assert cs==out
if args.write:args.write.write_text(json.dumps(out,separators=(',',':'))+'\n')
if args.lean:
    digits=','.join(map(str,cv(W)))
    src=f'''module
public import SDIRKSevenFourClockRearZ9Program

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

def rearZ9Norm : Int := "{n}".toInt?.getD 0
def rearZ9Weight : RZZ := rearZ9Load "{digits}"

end RKResearch.Certified.MixedResidue.AAFour
end
'''
    args.lean.write_text(src)
print('rear Z rank-nine certificate, norm digits',len(str(n)),
      'largest inverse coefficient',max(len(str(abs(k))) for k in cv(W)),
      'seconds',round(monotonic()-t0,2),flush=True)
