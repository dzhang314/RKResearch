#!/usr/bin/env python3
"""Enumerate unordered forests by size and check every literal rooted-tree condition."""
import json,sys
from pathlib import Path
expected=[1,1,2,4,9,20,48,115,286,719]
def verify(path):
 D=json.loads(Path(path).read_text());A=D['A'];b=D['b'];m=D['modulus'];n=len(A)
 assert n==len(b)==len(D['c'])==15 and all(len(row)==n for row in A)
 assert all(all(A[i][j]%m==0 for j in range(i,n)) for i in range(n))
 assert [sum(r)%m for r in A]==D['c']
 # The leaf stores gamma, and its A*Phi vector for arbitrary root attachment.
 trees=[(1,1,[sum(r)%m for r in A])];counts=[1]; assert sum(b)%m==1
 def forests(j,remain):
  if not remain:yield ();return
  for k in range(j,len(trees)):
   nd=trees[k][0]
   if nd>remain:break
   for tail in forests(k,remain-nd):yield (k,)+tail
 for size in range(2,11):
  new=[]
  for f in forests(0,size-1):
   gamma=size;phi=[1]*n
   for k in f:
    _,d,v=trees[k];gamma=gamma*d%m;phi=[a*x%m for a,x in zip(phi,v)]
   assert (gamma*sum(x*y for x,y in zip(phi,b))-1)%m==0,(path,size,f)
   new.append((size,gamma,[sum(ai*x for ai,x in zip(row,phi))%m for row in A]))
  trees+=new;counts.append(len(new))
 assert counts==expected and sum(counts)==1205
 defect=(11*sum(w*pow(x,10,m)for w,x in zip(b,D['c']))-1)%m
 assert defect==D['bush_defect'] and pow(defect,-1,m)*defect%m==1
 print(Path(path).name, 'modulus',m,'shape strict 15; all',sum(counts),'tree conditions pass; normalized 11-bush',defect,'inverse',pow(defect,-1,m),'counts',','.join(map(str,counts)))
if __name__=='__main__':
 for name in sys.argv[1:]:verify(name)
