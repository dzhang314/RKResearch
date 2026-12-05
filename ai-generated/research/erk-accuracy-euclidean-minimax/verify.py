"""Independent exact check of explicit common A, elementary weights and full stability R."""
from fractions import Fraction as Q
from pathlib import Path
from functools import cache
from collections import Counter
from itertools import product
import json,math,sys
def tup(x):return tuple(tup(v)for v in x)
def canon(t):return tuple(sorted(map(canon,t),key=repr))
@cache
def sz(t):return 1+sum(sz(v)for v in t)
@cache
def factorial(t):return sz(t)*math.prod(factorial(v)for v in t)
@cache
def symmetry(t):return math.prod(symmetry(v)for v in t)*math.prod(math.factorial(i)for i in Counter(t).values())
def rec(A,t):
 if not t:return [Q(1)]*len(A)
 child=[rec(A,u)for u in t];v=[Q(1)]*len(A)
 for U in child:
  for i,r in enumerate(A):v[i]*=sum(a*x for a,x in zip(r,U))
 return v
def check(path):
 z=json.loads(Path(path).read_text());A=[list(map(Q,r))for r in z['A']];n=z['grade'];s=z['stages'];assert len(A)==s
 assert all(len(r)==i for i,r in enumerate(A))
 T=[tup(t)for t in z['treeOrderThroughN']];expected={1:1,2:1,3:2,4:4,5:9,6:20}
 for j in range(1,n+1):
  a=[t for t in T if sz(t)==j]
  assert len(set(map(canon,a)))==len(a)==expected[j]
  assert all(all(u in T for u in t)for t in a)
 # Independent direct nilpotence via all products of strictly lower A.
 V=[[Q(int(i==j))for j in range(s)]for i in range(s)]
 for _ in range(n):
  V=[[sum(a*V[k][j]for k,a in enumerate(r))for j in range(s)]for r in A]
 assert all(x==0 for row in V for x in row)
 R=[];E=[]
 for k,w in z['methods'].items():
  b=list(map(Q,w['b']));c=[]
  for t in T:
   x=sum(a*v for a,v in zip(b,rec(A,t)));assert x==Q(w['elementaryWeightsThroughN'][len(c)])
   c.append((x-Q(1,factorial(t)))/symmetry(t))
  assert all(e==0 for t,e in zip(T,c)if sz(t)<n)
  g=[e for t,e in zip(T,c)if sz(t)==n];assert g==list(map(Q,w['conventionalResidualsGradeN']))
  leaf=();t=((leaf,),);u=(leaf,leaf);S=[((t,),),((u,),),(leaf,t),(leaf,u)]
  for _ in range(n-5):S=[(v,)for v in S]
  E0=dict(zip(S,(Q(1),Q(1),Q(1),Q(1 if k=='all-positive'else -1))))
  assert g==[E0.get(t,Q(0))for t in T if sz(t)==n]
  assert sum(map(abs,g))==4 and any(g)
  r=[Q(1)];t=()
  for _ in range(n):
   r.append(sum(a*v for a,v in zip(b,rec(A,t))));t=(t,)
  assert r==list(map(Q,w['R']))
  R.append(r);E.append(g)
 assert R[0]==R[1] and list(map(abs,E[0]))==list(map(abs,E[1]))
 print(json.dumps({'grade':n,'stageCount':s,'conditionsEach':len(T),'ordinaryOrder':n-1,'sameFullR':True,
     'sameAbsoluteConventionalResiduals':True,'weightVectorsAndNilpotenceExact':True},indent=1,sort_keys=True))
if __name__=='__main__':check(sys.argv[1]if len(sys.argv)>1 else 'tableaux.json')
