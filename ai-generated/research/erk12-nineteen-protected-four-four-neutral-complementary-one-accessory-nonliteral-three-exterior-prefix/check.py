"""Exact causal matrices with one physical raw reflection equal to an honest reflection."""
import sys
from pathlib import Path
import importlib.util
source=Path(__file__).resolve().parent.parent/'erk12-nineteen-protected-four-four-neutral-complementary-literal-complete'/'check.py'
spec=importlib.util.spec_from_file_location('fixed_geometry',source);fixed=importlib.util.module_from_spec(spec);spec.loader.exec_module(fixed)
K,P0,T,degdrop,geometry,orbits,prod=[getattr(fixed,n) for n in ('K','P0','T','degdrop','geometry','orbits','prod')]
from itertools import combinations
from functools import reduce
def det(z):
 if len(z)==1:return z[0][0]
 return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in z[1:]]) for i,a in enumerate(z[0]))
def aff(s,f):
 return [(s[1]-s[0])*(f[j]-f[0])-(s[j]-s[0])*(f[1]-f[0]) for j in range(2,len(s))]
def prodx(items):return prod(items,start=P0(1))
def cleared_ratio(M,nu,xi):
 n=len(nu)
 return [prodx(nu[t] for t in range(n) if t!=j)*sum(M[j][i]*xi[i] for i in range(n)) for j in range(n)]
def first_q(M,s,q):
 mat=[[P0(M[i][j])-(T*(s[i]-s[q]) if i==j else 0) for j in range(4)] for i in range(4)]
 D=det(mat);assert D.degree()==3
 rd=lambda p:p.div(D)[1]
 nu=[(-1)**i*det([r[:i]+r[i+1:] for r in mat[:3]]) for i in range(4)];assert all(D.gcd(f).degree()==0 for f in nu)
 den=[rd(prodx(nu[t] for t in range(4) if t!=j)) for j in range(4)]
 tests=[]
 for i in range(4):
  vals=[rd(M[j][i]*den[j]) for j in range(4)]
  eq=aff(s,vals);tests.append(reduce(P0.gcd,[D,*eq]).degree())
 # Clear v denominators and two collinearities; top coefficient vanishes by eigen-relation.
 from lobatto import monic
 fs=[monic(s[j] for j in range(4) if j!=i) for i in range(4)]
 eq=[]
 for l in range(3):
  v=[rd(den[j]*sum(M[j][i]*nu[i]*fs[i][l] for i in range(4))) for j in range(4)]
  eq.append(aff(s,v))
 x,y=zip(*eq)
 pp=lambda i,j:rd(x[i]*y[j]-x[j]*y[i])
 a=pp(0,2);R=rd(a*a-pp(0,1)*pp(1,2))
 tests.append(D.gcd(R).degree())
 return tests

def other(M,s,q):
 P=[i for i in range(4) if i!=q];S=[s[i] for i in P];A=[[M[i][j] for j in P] for i in P]
 r=[M[q][i] for i in P];assert all(r)
 nu=[P0(1),T,-(P0(r[0])+T*r[1])/r[2]]
 guards=[x for x in nu if x.degree()>0];D=degdrop(aff(S,cleared_ratio(A,nu,nu))[0],guards)
 assert D.degree()>=0
 if D.degree()==0:return [0,0]
 rd=lambda p:p.div(D)[1]
 den=[rd(prodx(nu[t] for t in range(3) if t!=j)) for j in range(3)]
 # second q raw: xi_q fixed from the zero q component of M xi
 b=[nu[t]/(S[t]-s[q]) for t in range(3)];xq=-sum(ri*bi for ri,bi in zip(r,b))/M[q][q]
 vals=[rd(den[j]*(sum(A[j][t]*b[t] for t in range(3))+M[P[j]][q]*xq)) for j in range(3)]
 first=D.gcd(aff(S,vals)[0]).degree()
 # other exterior second: linear Cauchy numerator determines its value.
 alpha=[x*y for x,y in zip(r,nu)]
 B=sum(a*t for a,t in zip(alpha,S));C=sum(alpha[i]*S[i-1]*S[i-2] for i in range(3))
 # prod(Z-S_j): numerator = C+B*Z, since sum(alpha)=0.
 ww=[B*t+C for t in S];gg=degdrop(D,[B,*ww]);assert gg.degree()>=0
 if not gg.degree():return [first,0]
 b=[rd(nu[t]*prodx(ww[l] for l in range(3) if l!=t)) for t in range(3)]
 vals=[rd(den[j]*sum(A[j][t]*b[t] for t in range(3))) for j in range(3)]
 return [first,gg.gcd(aff(S,vals)[0]).degree()]
def run(pi,asserts=False):
 v,s,G,be,N,B,E=geometry(pi);s=s[1:];M=[[N[j][i] for j in range(1,5)] for i in range(1,5)]
 for q in range(4):
  a=first_q(M,s,q);b=other(M,s,q)
  if any(a+b):print('FAIL',pi,q,a,b,flush=True)
  if asserts:assert not any(a+b)
if __name__=='__main__':
 for p in orbits():run(p,True);print('PASS',''.join(map(str,p)),'four collision roles: honest successor, two orders of distinct raws, repeated-clock successor')
