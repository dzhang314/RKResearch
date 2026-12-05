"""Exact full-rank audit of all shared-stage primary output condition systems."""
from fractions import Fraction as Q
from functools import cache
import hashlib,json,math,sys
from pathlib import Path
@cache
def size(t):return 1+sum(map(size,t))
@cache
def fac(t):return size(t)*math.prod(map(fac,t))
@cache
def trees(n):
 if n==1:return ((),)
 a=[t for i in range(1,n)for t in trees(i)]
 def rec(r,j):
  if r==0:yield ();return
  for i in range(j,len(a)):
   t=a[i];d=size(t)
   if d<=r:
    for p in rec(r-d,i):yield (t,)+p
 return tuple(rec(n-1,0))
def rank(rows):
 B={}
 for v in rows:
  v=list(map(Q,v))
  for i,r in sorted(B.items()):
   if (a:=v[i]):v=[x-a*y for x,y in zip(v,r)]
  i=next((i for i,x in enumerate(v)if x),None)
  if i is not None:
   a=v[i];B[i]=[x/a for x in v]
 return len(B)
def one(z):
 b=tuple(map(Q,z['b']));A=tuple(tuple(map(Q,r[:i]))for i,r in enumerate(z['A']));s=len(b);p=z['p']
 @cache
 def phi(t):return tuple(math.prod(w)for w in zip(*(ap(u)for u in t)))if t else (Q(1),)*s
 @cache
 def ap(t):
  v=phi(t);return tuple(sum(a*x for a,x in zip(r,v))for r in A)
 low=[(t,phi(t))for j in range(1,p+1)for t in trees(j)]
 more=[(t,phi(t))for t in trees(p+1)]
 assert all(sum(a*x for a,x in zip(b,v))*fac(t)==1 for t,v in low)
 assert any(sum(a*x for a,x in zip(b,v))*fac(t)!=1 for t,v in more)
 R=[v for t,v in low];S=R+[v for t,v in more];C=[v+(Q(1,fac(t)),)for t,v in low+more]
 k,kk,a=rank(R),rank(S),rank(C);assert k==kk==s and a==s+1
 return {'stages':s,'p':p,'rankThroughP':k,'rankThroughPplus1':kk,'augmentedRankThroughPplus1':a,
         'lowerConditions':len(R),'gradePplus1Conditions':len(more)}
if __name__=='__main__':
 f=Path(sys.argv[1])if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'erk-accuracy-embedded-adaptive/tableaux.json'
 z=json.loads(f.read_text());r={n:one(t)for n,t in z.items()}
 print(json.dumps({'inputSHA256':hashlib.sha256(f.read_bytes()).hexdigest(),'ranks':r},sort_keys=True,indent=1))
