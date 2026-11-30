"""Fixed-grade original Sylvester determinant by sparse minor DP, reducing the coefficient algebra at every multiplication."""
from functools import lru_cache
def syl(a,b,red,coef,ix=0):
 m,n=int(a.degrees()[ix]),int(b.degrees()[ix]);assert m>0 and n>0;zero=a-a;one=zero.context().constant(1);aa=[coef(a,ix,j) for j in range(m,-1,-1)];bb=[coef(b,ix,j) for j in range(n,-1,-1)];ls=[]
 for L,d in ((aa,n),(bb,m)):
  for i in range(d):ls.append([(i+j,x) for j,x in enumerate(L) if x]);
 @lru_cache(None)
 def calc(k,mask):
  if k==m+n:return one
  v=zero
  for j,x in ls[k]:
   if not mask>>j&1:continue
   w=calc(k+1,mask^(1<<j))
   if w:v+=(-1)**((mask%2**j).bit_count())*(x*w)
  return red(v)
 return calc(0,(1<<(m+n))-1)
