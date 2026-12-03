"""Literal five-row controls for the collision-safe, fourth-moment-free donor reconstruction."""
from fractions import Fraction as Q
from itertools import product
from math import prod

def marks(roots):
 a=[1]
 for r in roots:
  b=[0]*(len(a)+1)
  for i,v in enumerate(a):b[i]-=r*v;b[i+1]+=v
  a=b
 return a

def read(w,roots):return sum(a*v for a,v in zip(marks(roots),w))
tally=[0]*4
for X,Z in [(Q(1),Q(3,2)),(Q(-1),Q(3)),(Q(3),Q(5)),(Q(2,3),Q(4,3))]:
 for t in {Q(1),X,2-X,Z,2-Z,Q(-4,3),Q(5,9)}:
  v=2-t
  if not t or not v:continue
  roots=[0,X,Z,t,v];fixed=roots[:3];r=[Q(3,7),Q(-9,4),Q(2,3),Q(4,7),Q(-1,9)]
  ratios=[Q(-3,5),Q(8,9),Q(-1,7)]
  U=[k*y for k,y in zip(ratios,r)]+[Q(3,11),Q(-8,3)]
  for dead,slack in product(range(6),[Q(0),Q(-73,19),Q(1,17)]):
   b=[0 if i==dead else Q((i+2)*(-1)**i,2*i+1) for i in range(5)]
   m=[x*y for x,y in zip(b,r)];n=[x*y for x,y in zip(b,U)];q=[x*y*y for x,y in zip(b,r)]
   moments=lambda a,l:[sum(aa*c**k for aa,c in zip(a,roots)) for k in range(l)]
   W=moments(m,5);V=moments(n,5);V[4]-=slack;K=moments(q,2)
   Fi=lambda i,s:prod(s-y for j,y in enumerate(fixed) if i!=j)
   B=[read(W,[t,v]+[q for j,q in enumerate(fixed) if j!=i]) for i in range(3)]
   D=[read(V,[t,v]+[q for j,q in enumerate(fixed) if j!=i]) for i in range(3)]
   lam=ratios[1]*B[1]-D[1]
   assert lam==slack and all(D[i]+lam==ratios[i]*B[i] for i in range(3))
   for a,c,idx in [(t,v,3),(v,t,4)]:
    F=prod(a-y for y in fixed)
    M=read(W,fixed+[c]);N=read(V,fixed+[c])+lam
    H=F*(K[1]-c*K[0])+sum(r[i]*Fi(i,a)*B[i]/Fi(i,s) for i,s in enumerate(fixed))
    L=F*(a-c)
    assert (M,N,H)==tuple(L*z[idx] for z in (m,n,q)) and H*N==U[idx]*M*M
    tally[0]+=1;tally[1]+=a in fixed;tally[2]+=b[idx]==0;tally[3]+=a==c
print('exact donor evaluations / fixed collisions / silent evaluated donor / coincident donors:',*tally)
print('all three unsaturated actual cardinal quantities and both donor products matched')
