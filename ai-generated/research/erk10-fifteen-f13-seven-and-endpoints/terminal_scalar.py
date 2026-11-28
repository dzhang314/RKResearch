"""The exact affine moment ledger, including the singular division-free cell q=4."""
from itertools import product
from late_endpoint import mul,prim
from scalar import moment,monic
def vals():
 out={}
 for q in range(2,13):
  M=monic([0,0,q,q]);JM=prim(M)
  A=[]
  B=[]
  for m,n in product(range(13),repeat=2):
   U=mul([-1,1],[n,m,1]);UJ=mul(U,JM)
   if moment(UJ) or moment(UJ,1):continue
   s0,s1,s2=[moment(mul(U,M),j)for j in range(3)]
   D=(s0*s2-s1*s1)%13
   A.append((m,n,D))
   for t in range(13):
    if ((s1-t*s0)%13,(s2-t*s1)%13)==(0,0):B.append((m,n,t))
  out[q]=(A,B)
 return out
if __name__=='__main__':
 D=vals()
 assert {q:b for q,(a,b) in D.items() if b}=={4:[(2,10,10),(6,9,1)]}
 for q,(A,B) in D.items():print(q,'first two + determinant',A,'all four',B)
 P=lambda m,n:[x for x in range(13)if not (x*x+m*x+n)%13]
 assert P(2,10)==[1,10] and P(6,9)==[10] and (2*10+6)%13==0
 print('q=4: first quadratic hits both horizon and t; second is double and t is horizon')
