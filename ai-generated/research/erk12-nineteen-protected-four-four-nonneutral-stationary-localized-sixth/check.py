"""Intersections of first- and second-advance clock polynomials in the fixed field."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from lobatto import K,roots,monic,J
from polynomial import P0
from itertools import permutations


def det(A):
 if len(A)==1:return A[0][0]
 return sum(((-1)**i*f*det([r[:i]+r[i+1:] for r in A[1:]]) for i,f in enumerate(A[0])),0)
def run(i,j,earlier=False):
 a0=roots[i];a=roots[j];A=1-a;u=2*A/3;B=1-a0 if earlier else A
 p=monic(1-roots[k] for k in range(5) if k not in (i,j))
 def pp(x):return P0(p)(x)
 # endpoint masses from the canonical 0/1 moment equations, even if an extra canonical site is at reflected zero
 E=J([K(0),*p],B)/(A*pp(A));O=(J(p,B)-E*pp(A))/pp(K(0))
 # fixed canonical moments of actual first advance
 mom=[B**(n+1)/(n+1)-E*A**n-(O if n==0 else 0) for n in range(5)]
 b=[mom[n+1]-u*mom[n] for n in range(4)]
 # b[k+2] = S b[k+1]-P b[k] (recurrence for the two other canonical clocks)
 V=b[1]*(-b[1])-(-b[0])*b[2];assert V
 S=(b[2]*(-b[1])-(-b[0])*b[3])/V
 P=(b[1]*b[3]-b[2]*b[2])/V
 g=P0([P,-S,1]);assert g.degree()==2
 X=P0([0,1]);x=P0(A);y=P0(u);z=P0(0);one=P0(1)
 M=[[k**r for k in (X,x,y,z)]+[P0(B**(r+2)/((r+1)*(r+2)))] for r in range(4)]
 M.append([P0(p),z,P0(pp(u)),z,z])
 f=det(M);h=g.gcd(f)
 return g.degree(),f.degree(),h.degree()
if __name__=='__main__':
 for i,j in permutations(range(5),2):
  pairs=(run(i,j),run(i,j,True))
  assert pairs==((2,3,0),(2,3,0))
  print('PASS earlier',i,'later',j,'both source clocks: fixed quadratic, cubic, unit gcd')
 print('PASS 20 ordered fixed pairs x 2 genuinely different grade-six inputs.')
