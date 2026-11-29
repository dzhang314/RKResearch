from finish import *
from pathlib import Path
from functools import cache
from math import prod
import mpmath as mp,json
mp.mp.dps=180;Q=lambda n,d=1:mp.mpf(n)/d
rt=Path(__file__).with_name('root.json')
T=json.loads(rt.read_text());xs=[Q(x,2**T['bits'])for x in T['center']];tol=Q(1,10**135)
A,b,pre,aux=build(xs,Q)
@cache
def grow(t):
 out={tuple(sorted((*t,())))}
 for i,c in enumerate(t):out|={tuple(sorted((*t[:i],v,*t[i+1:])))for v in grow(c)}
 return out
@cache
def size(t):return 1+sum(map(size,t))
@cache
def fact(t):return size(t)*prod(map(fact,t))
rows=[q for j,(_,bb,th)in enumerate(pre)for q in bb[:3-j]]+[b];shifts=[1,2,3,1,2,1,0];precision=[8,8,8,9,9,10,11]
trees={()};J={};err=[Q(0)]*7;counts=[0]*7
for n in range(1,12):
 for t in trees:
  v=[prod((J[h][i]for h in t),start=Q(1))for i in range(17)]
  for j,(q,k,lim)in enumerate(zip(rows,shifts,precision)):
   if n<=lim:
    er=abs(fact(t)*prod(range(n+1,n+k+1))*dot(v,q,Q)-1)
    if er>err[j]:err[j]=er
    counts[j]+=1
  if n<11:J[t]=[dot(a,v,Q)for a in A]
 if n<11:trees=set().union(*(grow(v)for v in trees))
print('orders',precision,'shifts',shifts,'counts',counts,'max factorial-normalized residuals',[mp.nstr(v,6)for v in err],flush=True)
print('next size-twelve bush normalized defect',mp.nstr(12*dot(b,[sum(q)**11 for q in A],Q)-1,20))
assert counts==[200,200,200,486,486,1205,3047] and max(err)<tol
