#!/usr/bin/env python3
"""All scalar and genuine dual score profiles for ten distinct F13 high labels."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
from scalars import *
def kernel(A):
 r,B=mat(A);n=len(A[0]);piv=[next(i for i,v in enumerate(row)if v)for row in B[:r]]
 L=[]
 for j in range(n):
  if j in piv:continue
  col=[0]*n;col[j]=1
  for i,row in zip(piv,B):col[i]=-row[j]%p
  assert not any(D(aa,col)for aa in A)
  L.append(col)
 return L
def cen():
 count=Counter()
 out=[]
 for K in combinations(range(2,13),9):
  count['anchored meshes']+=1
  C=(1,*K); O=(0,*C)
  H={x:Hprime(C,x)for x in C};G={x:(x-1)*I(x*H[x])%p for x in C}
  assert not G[1] and all(G[x]for x in K)
  Vd=[[pow(x,k,p)for x in O[:-1]]for k in range(10)]
  for free in range(p):
   r,R=mat([a+[(I(k+1)-free*pow(O[-1],k,p))%p]for k,a in enumerate(Vd)])
   assert r==10
   W=tuple(a[-1]for a in R)+(free,)
   assert moments(O,W)==tuple(I(k)for k in range(1,11))
   if not W[1]:continue
   nw=[[w*pow(x,j,p)%p for x,w in zip(C,W[1:])]for j in range(6)]
   count['scored endpoint']+=1
   for a,b in ([(1,q)for q in range(p)]+[(0,1)]):
    u=[G[x]*(a+b*x)%p for x in C]
    assert u[0]==0 and sum(bool(t)for t in u)>=8
    assert all(sum(v*pow(x,j,p)for v,x in zip(u,C))%p==0 for j in range(1,8))
    kl=kernel(nw+[[s*pow(x,j,p)%p for s,x in zip(u,C)]for j in range(4)])
    count['dual equation rank '+str(10-len(kl))]+=1
    if not kl:continue
    assert len(kl)==1
    d=kl[0]
    if any(sum(w*pow(x,k,p)*z*z for x,w,z in zip(C,W[1:],d))%p for k in (0,1)):continue
    pos=[j for j,z in enumerate(d)if z]
    count['surviving tilt supports '+str(len(pos))]+=1
    mode=0 if len(pos)==1 else 1
    if not mode:
     j=pos[0]
     assert not u[j] and not W[j+1]
    else:assert len(pos)==9
    out.append(dict(mode=mode,x=C,w=W[1:],old=W[0],u=u,d=d,cofactor=[a,b]))
 assert count==dict((('anchored meshes',55),('scored endpoint',660),('dual equation rank 10',8514),
                    ('dual equation rank 9',726),('surviving tilt supports 1',468),
                    ('surviving tilt supports 9',12)))
 return count,out
if __name__=='__main__':
 counts,rows=cen()
 print(dict(counts))
 Path('seeds.json').write_text(json.dumps(rows,indent=None,separators=(',',':'))+'\n')
 with Path('seeds.txt').open('w')as f:
  print(len(rows),file=f)
  for r in rows:
   print(r['mode'],r['old'],file=f)
   for k in ('x','w','u','d'):print(*r[k],file=f)
