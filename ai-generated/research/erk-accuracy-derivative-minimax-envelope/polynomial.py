"""Exact polynomial field extraction and derivative tensors at a state."""
from core import *
from rkstep import Program
import itertools
def clean(r):return {k:Q(v)for k,v in r.items()if v}
def plus(a,b,s=1):
 r=a.copy()
 for k,x in b.items():r[k]=r.get(k,0)+s*x
 return clean(r)
def mul(a,b):
 r={}
 for k,x in a.items():
  for l,y in b.items():z=tuple(sorted(k+l));r[z]=r.get(z,0)+x*y
 return clean(r)
class Poly:
 def __init__(self,m):
  P=Program(m);d=P.d;assert not P.has_time
  V=[{(i,):Q(1)}for i in range(d+1)]
  for op,*args in P.ops[d+1:]:
   if op=='const':V.append({():Q(args[0])}if args[0]else {});continue
   a=V[args[0]]
   if op=='neg':V.append({j:-x for j,x in a.items()});continue
   b=V[args[1]]
   if op=='add':r=plus(a,b)
   elif op=='sub':r=plus(a,b,-1)
   elif op=='mul':r=mul(a,b)
   else:assert set(b)=={()};r={k:x/b[()]for k,x in a.items()}
   V.append(r)
  self.d=d;self.rows=[V[j]for j in P.outputs];assert all(d not in k for r in self.rows for k in r)
  self.degree=max(map(len,[k for r in self.rows for k in r]))
def derivatives(P,y):
 D={}
 for m in range(P.degree+1):
  R=[]
  for row in P.rows:
   r={}
   for k,a in row.items():
    if len(k)<m:continue
    for ix in itertools.permutations(range(len(k)),m):
     q=tuple(k[i]for i in ix);v=a*math.prod(y[k[i]]for i in range(len(k))if i not in ix)
     r[q]=r.get(q,0)+v
   R.append(tuple((k,a)for k,a in sorted(r.items())if a))
  D[m]=R
 return D
def induced_l1(D):
 # Exact norm of a multilinear map on l1: maximum output l1 over basis tuples.
 z={}
 for k,R in D.items():
  u={}
  for r in R:
   for a,v in r:u[a]=u.get(a,0)+abs(v)
  z[k]=max(u.values(),default=Q(0))
 return z
def fields(P,y,grades):
 D=derivatives(P,y);M=induced_l1(D);zero=(Q(0),)*P.d
 @cache
 def f(t):
  k=len(t)
  if k not in D:return zero,zero,Q(0)
  V=[f(u)for u in t];a=[v[0]for v in V];b=[v[1]for v in V]
  U=tuple(sum(c*math.prod(a[j][i]for j,i in enumerate(ix))for ix,c in row)for row in D[k])
  B=tuple(sum(abs(c)*math.prod(b[j][i]for j,i in enumerate(ix))for ix,c in row)for row in D[k])
  R=M[k]*math.prod(v[2]for v in V)
  assert all(abs(u)<=v for u,v in zip(U,B)) and sum(B)<=R
  return U,B,R
 out={}
 for n in grades:
  out[n]=[(v,sum(map(abs,v)),sum(w),r)for t in trees(n)for v,w,r in [f(t)]]
 f.cache_clear()
 return M,out
