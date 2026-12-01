"""Exact affine solves, low univariate algebra, all unlabeled rooted trees through order eight."""
from math import prod
class Reject(Exception):pass
def need(ok,what):
 if not ok:raise Reject(what)
def zero(x):return x.is_zero()
def solve(K,A,b,n,tag,allp=False):
 M=[[K(x)for x in r]+[K(v)]for r,v in zip(A,b)];assert len(A)==len(b)and all(len(r)==n for r in A);piv=[];j=0
 for k in range(n):
  i=next((i for i in range(j,len(M))if not zero(M[i][k])),None)
  if i is None:continue
  M[i],M[j]=M[j],M[i];t=M[j][k];M[j]=[x/t for x in M[j]]
  for ii in range(len(M)):
   if ii!=j and not zero(M[ii][k]):
    t=M[ii][k];M[ii]=[x-t*y for x,y in zip(M[ii],M[j])]
  piv.append(k);j+=1
 need(all(zero(r[-1])for r in M[j:]),tag+' inconsistent')
 if allp:need(j==n,tag+' not full column rank')
 x=[K(0)]*n
 for i,k in enumerate(piv):x[k]=M[i][-1]
 return x,piv
def dot(K,a,b):return sum((x*y for x,y in zip(a,b)),K(0))
def ev(K,p,x):return sum((a*x**i for i,a in enumerate(p)),K(0))
def trim(p):
 p=list(p)
 while p and zero(p[-1]):p.pop()
 return p
def rem(K,p,q):
 p=trim(p);q=trim(q);assert q
 while len(p)>=len(q):
  a=p[-1]/q[-1];j=len(p)-len(q)
  for i in range(len(q)):p[i+j]-=a*q[i]
  p=trim(p)
 return p
def monic(p):return [x/p[-1]for x in p]if p else []
def gcd(K,p,q):
 p,q=trim(p),trim(q)
 while q:p,q=q,rem(K,p,q)
 return monic(p)
def remove(K,p,z):
 while len(p)>1 and zero(ev(K,p,z)):
  v=[K(0)]*(len(p)-1);v[-1]=p[-1]
  for i in range(len(v)-1,0,-1):v[i-1]=p[i]+z*v[i]
  assert zero(p[0]+z*v[0]);p=v
 return p
def monoms(j):return [(a,b)for d in range(j+1)for b in range(d//2+1)for a in[d-2*b]]
def row(k,x,z):
 return [x**a*z**b for a,b in k]
def prim(K,m,w,x):return sum((q*x**(a+1)/(a+1)for(a,b),q in zip(m,w)if not b),K(0))
def rooted(K,A,b,limit=8):
 n=len(b);sizes=[[],[()]];fac={():1};vec={():[K(1)]*n};defs={}
 def forests(rem,nodes,lo=0):
  if rem==0:yield ();return
  for i in range(lo,len(nodes)):
   size,t=nodes[i]
   if size>rem:break
   for rest in forests(rem-size,nodes,i):yield (t,)+rest
 for deg in range(2,limit+1):
  nodes=[(i,t)for i in range(1,deg)for t in sizes[i]];ts=list(forests(deg-1,nodes));sizes.append(ts)
  for t in ts:
   fac[t]=deg*prod(fac[v]for v in t)
   for v in t:
    if v not in defs:defs[v]=[dot(K,r,vec[v])for r in A]
   vec[t]=[prod((defs[v][i]for v in t),start=K(1))for i in range(n)]
 counts=[len(ts)for ts in sizes[1:]]
 if limit==8:assert counts==[1,1,2,4,9,20,48,115]
 for k,ts in enumerate(sizes[1:],1):
  for i,t in enumerate(ts):
   need(zero(dot(K,b,vec[t])*fac[t]-1),'ordinary rooted tree '+str(k)+':'+str(i))
 return counts
