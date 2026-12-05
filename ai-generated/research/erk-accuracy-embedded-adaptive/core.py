"""Exact rational tableau, rooted tree, Picard chain correction tools."""
from pathlib import Path
from functools import cache
from collections import Counter
import gmpy2 as G
import math,json,hashlib,gzip
Q=G.mpq;Z=G.mpz;BASE=Path(__file__).resolve().parent;REPO=BASE.parents[1]/'rk-main/ai-generated/research'
def gzwrite(p,z):
 with gzip.GzipFile(p,'wb',mtime=0)as f:f.write(json.dumps(z,sort_keys=True,separators=(',',':'),allow_nan=False).encode())
def gzread(p):
 with gzip.open(p,'rt')as f:return json.load(f)
def dump(p,z):Path(p).write_text(json.dumps(z,sort_keys=True,indent=1,allow_nan=False)+'\n')
def load(z):
 A,b=z['A'],z['b']
 assert len(A)==len(b);R=[tuple(map(Q,r))for r in A]
 assert all(len(r)>=i and not any(r[i:])for i,r in enumerate(R))
 return tuple(r[:i]for i,r in enumerate(R)),tuple(map(Q,b))
def store(T):return {'A':[list(map(str,r))for r in T[0]],'b':list(map(str,T[1]))}
def poly(T):
 A,b=T;s=len(b);v=[Q(1)]*s;r=[Q(1)]
 for k in range(s):
  r.append(sum(a*y for a,y in zip(b,v)))
  v=[sum(a*y for a,y in zip(row,v))for row in A]
 while len(r)>1 and not r[-1]:r.pop()
 return tuple(r)
@cache
def size(t):return 1+sum(map(size,t))
@cache
def height(t):return 1+max(map(height,t),default=0)
@cache
def fac(t):return size(t)*math.prod(map(fac,t))
@cache
def sym(t):return math.prod(map(sym,t))*math.prod(math.factorial(v)for v in Counter(t).values())
@cache
def trees(n):
 if n==1:return ((),)
 a=[t for k in range(1,n)for t in trees(k)]
 def part(r,i):
  if not r:yield ();return
  for j in range(i,len(a)):
   t=a[j];d=size(t)
   if d<=r:
    for z in part(r-d,j):yield (t,)+z
 return tuple(part(n-1,0))
def correction(T,p,target=None):
 A,b=T;s=len(b);r=poly(T)
 # P_(p+1) as matched scalar standard. This deliberately removes the
 # leading chain residual while leaving all branched principal ones unchanged.
 target=tuple(Q(1,math.factorial(j))for j in range(p+2))if target is None else tuple(target)
 D=max(len(r),len(target))-1
 diff=[(target[j]if j<len(target)else Q(0))-(r[j]if j<len(r)else Q(0))for j in range(D+1)]
 assert not any(diff[:p+1])
 while len(diff)>1 and not diff[-1]:diff.pop()
 D=len(diff)-1
 if D==0:return T,diff,0
 AA=list(A);bb=list(b);ix=[None,0]
 for j in range(2,D+1):
  i=len(AA);row=[Q(0)]*i;row[ix[j-1]]=Q(1);AA.append(tuple(row));bb.append(Q(0));ix.append(i)
 for j in range(p+1,D+1):
  bb[ix[j]]+=diff[j];bb[ix[j-1]]-=diff[j]
 U=(tuple(AA),tuple(bb));assert poly(U)==target
 return U,diff,D-1
def scaled_weights(T,N):
 """Integer weights, common denominator D^n; no approximate solving."""
 A,b=T;s=len(b);D=Z(1)
 for r in A+(b,):
  for x in r:D=G.lcm(D,x.denominator)
 R=[[(j,Z(a*D))for j,a in enumerate(r)if a]for r in A]
 B=[(j,Z(a*D))for j,a in enumerate(b)if a]
 one=(Z(1),)*s
 def phi(t):
  if not t:return one
  ch=[av(x)for x in t]
  return tuple(math.prod(v)for v in zip(*ch))
 @cache
 def av(t):
  v=phi(t);return tuple(sum(a*v[j]for j,a in r)for r in R)
 O=[]
 for n in range(1,N+1):
  row=[]
  for t in trees(n):
   v=phi(t);row.append(sum(a*v[j]for j,a in B))
  O.append(row)
 av.cache_clear()
 return D,O
def weights(T,N):
 D,W=scaled_weights(T,N);return [[Q(x,D**n)for x in row]for n,row in enumerate(W,1)]
def roundT(T,q):
 A,b=T
 with G.context(precision=q):
  rn=lambda x:Q(G.mpfr(x))
  return tuple(tuple(map(rn,r))for r in A),tuple(map(rn,b))
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
