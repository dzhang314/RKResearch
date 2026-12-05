"""Deterministic layered elementary-weight surjection, exact rational certificate."""
from fractions import Fraction as Q
from functools import cache
from collections import Counter
import json,math,argparse
from pathlib import Path
@cache
def size(t):return 1+sum(map(size,t))
@cache
def fac(t):return size(t)*math.prod(map(fac,t))
@cache
def sym(t):return math.prod(map(sym,t))*math.prod(math.factorial(k)for k in Counter(t).values())
@cache
def depth(t):return 1+max(map(depth,t),default=0)
@cache
def trees(n):
 if n==1:return ((),)
 A=[t for i in range(1,n)for t in trees(i)]
 def part(r,j):
  if r==0:yield ();return
  for k in range(j,len(A)):
   t=A[k];d=size(t)
   if d<=r:
    for x in part(r-d,k):yield (t,)+x
 return tuple(part(n-1,0))
def through(n):return tuple(t for j in range(1,n+1)for t in trees(j))
def stage_rows(A,T):
 s=len(A)
 @cache
 def phi(t):
  if not t:return (Q(1),)*s
  return tuple(math.prod(v)for v in zip(*(av(u)for u in t)))
 @cache
 def av(t):
  v=phi(t)
  return tuple(sum(x*y for x,y in zip(r,v))for r in A)
 return [tuple(v)for v in zip(*(phi(t)for t in T))]
def add_basis(B,v):
 v=list(map(Q,v))
 for j,r in sorted(B.items()):
  if v[j]:
   a=v[j];v=[x-a*y for x,y in zip(v,r)]
 k=next((k for k,x in enumerate(v)if x),None)
 if k is None:return False
 a=v[k];B[k]=[x/a for x in v];return True
def determinant(A):
 A=[list(map(Q,r))for r in A];z=Q(1)
 for i in range(len(A)):
  k=next((k for k in range(i,len(A))if A[k][i]),None)
  if k is None:return Q(0)
  if k!=i:A[k],A[i]=A[i],A[k];z=-z
  a=A[i][i];z*=a
  for j in range(i+1,len(A)):
   b=A[j][i]/a
   A[j]=[x-b*y for x,y in zip(A[j],A[i])]
 return z
def solve(A,b):
 M=[list(map(Q,r))+[Q(x)]for r,x in zip(A,b)];n=len(M)
 for j in range(n):
  k=next(k for k in range(j,n)if M[k][j]);M[j],M[k]=M[k],M[j]
  a=M[j][j];M[j]=[x/a for x in M[j]]
  for i in range(n):
   if i!=j and M[i][j]:
    a=M[i][j];M[i]=[x-a*y for x,y in zip(M[i],M[j])]
 return tuple(r[-1]for r in M)
def layers(n):
 A=[()];records=[{'order':1,'stages':1,'determinant':'1','selectedCandidateTrees':[]}]
 for k in range(2,n+1):
  U=through(k-1);T=through(k);N=len(A);assert len(U)==N
  old=stage_rows(A,U);oldhigh=stage_rows(A,T);B={};assert all(add_basis(B,r)for r in oldhigh)
  ix={u:i for i,u in enumerate(U)};new=[];choices=[];E=oldhigh.copy()
  # The entire candidate list is a weighted lower-set evaluation grid.
  for i,t in enumerate(T):
   x=[Q(0)]*N
   for u in t:x[ix[u]]+=1
   row=tuple(math.prod(x[ix[u]]for u in v)for v in T)
   if add_basis(B,row):
    a=solve(tuple(zip(*old)),x);new.append(a+(Q(0),)*len(new));choices.append(i);E.append(row)
   if len(B)==len(T):break
  assert len(A)+len(new)==len(T)
  A+=new
  E2=stage_rows(A,T);assert E==E2
  det=determinant(E);assert det
  d=[]
  for row in A:d.append(1+max((d[j]for j,a in enumerate(row)if a),default=0))
  assert max(d)==k
  records.append({'order':k,'stages':len(A),'determinant':str(det),'selectedCandidateTrees':choices,'depth':max(d)})
 return A,records
def stab(A,b):
 N=len(b);v=[Q(1)]*N;r=[Q(1)]
 for _ in range(N):
  r.append(sum(x*y for x,y in zip(b,v)));v=[sum(a*x for a,x in zip(row,v))for row in A]
 while len(r)>1 and r[-1]==0:r.pop()
 return r
def canonical_example(n=5):
 assert n>=5
 leaf=();t=((leaf,),);u=(leaf,leaf)
 S=[((t,),),((u,),),(leaf,t),(leaf,u)]
 for _ in range(n-5):S=[(s,)for s in S]
 assert all(size(s)==n for s in S)
 T=through(n);A,H=layers(n);E=stage_rows(A,T);d={}
 for name,sign in [('all-positive',1),('mixed-sign',-1)]:
  e={t:Q(0)for t in T};e.update(dict(zip(S,(Q(1),Q(1),Q(1),Q(sign)))))
  target=[Q(1,fac(t))+sym(t)*e[t]for t in T]
  b=solve(tuple(zip(*E)),target)
  assert [sum(x*y for x,y in zip(r,b))for r in zip(*E)]==target
  a=stab(A,b)
  assert a==[Q(1,math.factorial(j))for j in range(n)]+[Q(1,math.factorial(n))+1]
  d[name]={'b':list(map(str,b)),'R':list(map(str,a)),'conventionalResidualsGradeN':[str(e[t])for t in trees(n)],
           'elementaryWeightsThroughN':list(map(str,target))}
 assert d['all-positive']['R']==d['mixed-sign']['R']
 return {'grade':n,'order':n-1,'stages':len(A),'A':[list(map(str,r))for r in A],'treeOrderThroughN':T,
         'gradeNSupportIndices':[trees(n).index(t)for t in S],'layers':H,'methods':d}
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--grade',type=int,default=5);a=p.parse_args()
 print(json.dumps(canonical_example(a.grade),sort_keys=True,indent=1))
