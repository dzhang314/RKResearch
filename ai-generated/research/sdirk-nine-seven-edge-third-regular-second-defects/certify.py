"""Original Q[q] norms for both second-defect-zero exits and the first/second equality obstruction."""
from flint import fmpq_poly as P,fmpq as Q
from math import comb,factorial
import json
from pathlib import Path
D=P([9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]);q=P([0,1]);T=7*q+2;c=3*q
def mul(a,b):
 v=[P([])]*(len(a)+len(b)-1)
 for i,r in enumerate(a):
  for j,s in enumerate(b):v[i+j]+=r*s
 return v
def det(A):
 if len(A)==1:return A[0][0]
 return sum((-1)**k*v*det([r[:k]+r[k+1:]for r in A[1:]])for k,v in enumerate(A[0]))
def norm(f):
 b=[f]
 for _ in range(2):
  u,v,w=b[-1];b.append([-4*w,u-3*w,v+6*w])
 return det(list(zip(*b)))
def generate():
 mu=lambda j:sum((comb(4,i)*comb(j,k)*(-1)**(4-i+j-k)*Q(factorial(k),factorial(i+k+1))*T**(i+k)for i in range(5)for k in range(j+1)),P([]));m=list(map(mu,range(5)));v=lambda p:sum(a*b for a,b in zip(p,m));fs=[]
 for p in ([-c,1],[-1,-2,1]):
  n=norm([v(mul(a,p))for a in ([3,-6,1],[-6,1],[1])]);fs.append(n)
 fs.append(m[2]-c*m[1]);assert [f.degree()for f in fs]==[21,24,6]and all(D.gcd(f)==P([1])for f in fs);print('complete rational norm degrees and equal-defect moment degree',*[f.degree()for f in fs],': all three original gcds with the degree-eight diagonal are one')
 return fs
if __name__=='__main__':generate()
