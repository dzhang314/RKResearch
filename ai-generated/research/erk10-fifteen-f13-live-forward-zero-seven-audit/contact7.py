"""True finite affine profile propagation with the six-visible-label cofactor."""
from hidden_core import *
from functools import lru_cache
from itertools import product
def fixtures():
 for i,W in enumerate(points(7)):
  V=[y for y in W if y not in (0,1)]
  G=gammas(V)
  assert len(V)==6
  yield i,W,V,G
SCALE=(1<<(p**4))-1
@lru_cache(11)
def evalmask(y):
 masks=[]
 for a,b in product(range(p),repeat=2):
  v=0
  for da,db in product(range(p),repeat=2):
   i=(a-y*da)%p+p*da+p*p*((b-y*db)%p+p*db)
   v|=1<<i
  masks.append(v)
 return masks
def cert(y,R,row,z,loc):
 Z=[v**4%p for v in y];Q=[r[-1]for r in R]
 b,K=row
 base=((dot(b,Z)-z**5*I(5))%p,dot(b,Q))
 return loc,base,[(dot(r,Z),dot(r,Q))for r in K]
def possible(W,G,y,rows,Lam):
 pp=pool(W[y],tuple(r[0]for r in rows))
 if not pp:return {}
 pos=I(G[y])
 bk=independent((r for _,_,K in rows for r in K),2)
 M=evalmask(y)
 rr={}
 for ww,r0 in pp:
  l=r0*pos%p
  if l not in Lam:continue
  if len(bk)==2:
   rr[l]=Lam[l]
   continue
  a,b=(pos*sum(w*r[1][i]for w,r in zip(ww,rows))%p for i in (0,1))
  masks=0
  if bk:
   s,t=bk[0]
   for v in range(p):
    masks|=M[(a+s*v)%p*p+(b+t*v)%p]
  else:masks=M[a*p+b]
  buf=(rr.get(l,0)|masks)&Lam[l]
  if buf:rr[l]=buf
 return rr

def union_start(leak):
 return {l:SCALE for l in (S1 if leak else {0})}
