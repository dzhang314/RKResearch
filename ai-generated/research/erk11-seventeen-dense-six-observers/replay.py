"""Exact flat-rooted physical source ranks for two eleven-row grade-six heads."""
import json
from pathlib import Path
from fractions import Fraction as F
from math import prod
here=Path(__file__).resolve().parent
T=[()]; sz=[1]
def children(n,i,lim):
 if not n:yield ();return
 for j in range(i,lim):
  if sz[j]>n:break
  for tail in children(n-sz[j],j,lim):yield (j,)+tail
for n in range(2,12):
 l=len(T);nf=list(children(n-1,0,l));T+=nf;sz += [n]*len(nf)
assert len(T)==3047 and [sz.count(i)for i in range(1,12)]==[1,1,2,4,9,20,48,115,286,719,1842]
def dot(r,v):return sum((a*b for a,b in zip(r,v)),F(0))
def run(tag):
 p=json.loads((here/(tag+'-prefix.json')).read_text());a,p=([[F(c)for c in r]for r in p[k]]for k in ['A','Pi'])
 assert len(a)==11 and len(p)==6 and all(len(row)<=i for i,row in enumerate(a)) and all(len(q)==11 for q in p)
 if tag=='short':
  # eval_1 Pi = E8; I Pi = literal incoming row of old stage 8.
  assert [sum(q[i]for q in p)for i in range(11)]==[int(i==7)for i in range(11)]
  assert [sum(q[i]/k for k,q in enumerate(p,1))for i in range(11)]==a[7]+[0]*4
 assert p[0]==[1]+[0]*10
 d=[]; e=[]
 for t,n in zip(T,sz):
  v=[prod(e[j][i]for j in t)for i in range(11)];e.append([n*dot(r,v)for r in a])
  err=[-dot(q,v)for q in p]+[F(0)]*5;err[n-1]+=1
  if n<=6:assert not any(err)
  if not t or sz[t[-1]]<=6:d.append((n,err))
 if tag=='short':assert all(r[0]==sum(r)==0 for n,r in d)
 else:assert all(r[0]==0 for n,r in d)
 piv={};rank_by_size=[]
 for k in range(7,12):
  for n,row in d:
   if n!=k:continue
   rr=row.copy()
   for j,base in sorted(piv.items()):
    v=rr[j]
    if v:rr=[a-v*b for a,b in zip(rr,base)]
   j=next((i for i,t in enumerate(rr) if t),None)
   if j is not None:v=rr[j];piv[j]=[u/v for u in rr]
  rank_by_size.append(len(piv))
 assert rank_by_size==([4,6,7,8,9]if tag=='short'else[5,7,8,9,10])
 print(tag,'dense through six. Cumulative flat defect ranks 7..11:',rank_by_size)
for tag in ['short','repair']:run(tag)
