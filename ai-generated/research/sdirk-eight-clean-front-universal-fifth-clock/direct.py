"""Rebuild the unnormalized 5x5 physical read without using the source remainder or resultant."""
from itertools import product
from pathlib import Path
import json,hashlib
from flint import nmod_poly
def det(M,p):
 M=[[(z%p) for z in r] for r in M];q=1
 for j in range(len(M)):
  k=next((k for k in range(j,len(M)) if M[k][j]),None)
  if k is None:return 0
  if k!=j:M[k],M[j]=M[j],M[k];q=-q
  q=q*M[j][j]%p
  for i in range(j+1,len(M)):
   z=M[i][j]*pow(M[j][j],-1,p)%p
   for l in range(j,len(M)):M[i][l]=(M[i][l]-z*M[j][l])%p
 return q%p
def solve(M,z,p):
 d=det(M,p);assert d;return [det([[z[i] if j==k else v for j,v in enumerate(row)] for i,row in enumerate(M)],p)*pow(d,-1,p)%p for k in range(len(M))]
def fit(xs,vs,p):return nmod_poly(solve([[(x**k)%p for k in range(len(xs))] for x in xs],vs,p),p)
def work(p,v,st):
 one=1; half=pow(2,-1,p);third=pow(3,-1,p);quarter=pow(4,-1,p)
 h2=(2+2*v)%p;h3=(2-2*v if st else 3+4*v)%p;m=(0 if st else (1+6*v)*half)%p
 A,B=h2,h3; a,b=(A-1)*half%p,(B-1-m)*half%p; K=json.loads((Path(__file__).with_name('polynomials.json')).read_text())['Star' if st else 'Arith']
 def expected(g,s,x):return sum(n*pow(den,-1,p)*pow(x,i,p)*pow(g,j,p)*pow(s,k,p)*pow(v,t,p) for i,j,k,t,n,den in K)%p
 scale=None; vals=[]
 for g,s in product((2,3,5,7,11),(9,13,19,23)):
  for q in (s-A,s-B,B-A):assert q%p
  LA=lambda y:(1+g*y*(-20+g*y*(90+g*y*(-140+70*g*y))))%p
  def obs(t,h,n,w,prev):
   return [h,t*h%p,LA(t),(t**3-t**4*quarter+2*h+sum(l*x**3 for l,x in zip(w,n)))%p,(h+sum(l*z for l,z in zip(w,prev)))%p]
  # Direct unknowns (first strict tap, second strict tap, third strict tap). The
  # strict first tap contributes only 2/3 of itself to the corrected third moment.
  U,T,W=solve([[1,1,1],[1,A,B],[2*third,A*A,B*B]],[s-1,s*s*half-s,s**3*third-s*s],p);H=U*half%p
  base=[obs(A,a,(),(),()),obs(B,b,(A,),(m,),(a,)),obs(s,H,(A,B),(T,W),(a,b))]
  def phys(x,h):
   ts=solve([[1,1,1],[A,B,s],[A*A,B*B,s*s]],[x-1-2*h,x*x*half-x-2*h,x**3*third-x*x-4*h*third],p)
   return obs(x,h,(A,B,s),ts,(a,b,H))
  def val(x):return det(base+[phys(x,0),phys(x,1)],p)
  # The determinant has grade <= 5. Interpolation also pays the marked roots,
  # by evaluating the divided formal polynomial (derivative values at a mark).
  xs=list(range(21,27));raw=fit(xs,[val(x) for x in xs],p)
  assert all(raw(x)==val(x) for x in (A,B,s,0,1,2,3,47))
  X=nmod_poly([0,1],p);q,r=divmod(raw,(X-A)*(X-B)*(X-s));assert not r and q.degree()<=2
  for x in (A,B,s,0,1,2,3,47):
   t=int(q(x))*pow((s-A)*(s-B),-1,p)%p;orig=expected(g,s,x)
   if scale is None and orig:scale=t*pow(orig,-1,p)%p
   assert scale and t==scale*orig%p;vals.append(t)
 print('independent original 5x5 physical read and marked quotients',p,v,('star' if st else 'arithmetic'),len(vals),scale,hashlib.sha256(repr(vals).encode()).hexdigest())
if __name__=='__main__':
 for p in (20113,20129):
  vs=[i for i in range(p) if 2*i*i%p==1];assert len(vs)==2
  for v,head in product(vs,(True,False)):work(p,v,head)
