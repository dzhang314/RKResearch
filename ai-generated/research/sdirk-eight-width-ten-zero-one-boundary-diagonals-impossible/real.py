from flint import fmpz_poly as Z
from pathlib import Path
import json,sys,time
X=Z([0,1]);O=X+1
def signv(f):
 s=0;n=0
 for a in f:
  z=(a>0)-(a<0)
  if z:
   if s*z<0:n+=1
   s=z
 return n
def rev(f,n):
 return Z([f[n-i]for i in range(n+1)])
def mulshift(f):
 return Z([a*2**k for k,a in enumerate(f(O))])
def one(f,n):
 q=rev(rev(f,n)(O),n);nodes=[(q,0)];leaves=[0,0];dep=0
 while nodes:
  h,k=nodes.pop();v=signv(h);dep=max(dep,k);assert k<500
  if v<=1:
   if v==1:assert h[0]*h[h.degree()]<0
   leaves[v]+=1;continue
  assert h(1)!=0
  for w in (mulshift(h),rev(mulshift(rev(h,n)),n)):
   c=w.content();nodes.append((w//c,k+1))
 return leaves,dep
def real(f):
 z=Z(f);n=z.degree();assert z[0]!=0
 return [(one(t,n),one(rev(t,n),n))for t in (z(-X),z)]
