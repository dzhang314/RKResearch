"""Two actual cut tensors and their division-free binary-cubic clock substitution, over Z[g]."""
from flint import fmpz_poly as Z
from itertools import combinations
from functools import lru_cache
from math import factorial
X=Z([0,1]);one=Z([1]);zero=Z([])
@lru_cache(None)
def stack(word):
 v=[one]
 for w in word:
  if w=='I':continue
  s=[zero]*(len(v)+1)
  for j,u in enumerate(v):
   if w=='N':s[j+1]+=u;s[j]-=X*u
   elif w=='C':s[j+1]+=(j+1)*u
   else:assert False
  v=s
 return sum((40320//factorial(j+1)*u for j,u in enumerate(v)),zero)
def targets(p):
 # pairs (slot, absolute mark ID from 0..3)
 n=len(p);z={}
 for mask in range(1<<n):
  w=list('NNNNNNN');m=0
  for j,(s,i) in enumerate(p):
   assert w[s]=='N';w[s]='I' if mask>>j&1 else 'C'
   if mask>>j&1:m|=1<<i
  z[m]=(-1)**mask.bit_count()*stack(''.join(w))
 return z
def prod(A,B):
 z={}
 for u,v in A.items():
  for i,j in B.items():
   assert not(u&i);z[u|i]=z.get(u|i,zero)+v*j
 return z
L=stack('NNNNNNN')
def covariance(S,l,r):
 l=[(S[i],i) for i in l];r=[(S[i]-1,i) for i in r]
 a=targets(l+r);b=prod(targets(l),targets(r));return {j:L*t-b[j] for j,t in a.items()}
def mov(F,i,j,U):
 c,a,b,d=(F.get(mask,zero) for mask in (0,1<<i,1<<j,(1<<i)|(1<<j)));u,z=U
 vv=[-(a*k+c*h) for k,h in zip(u,z)]+[d*k+b*h for k,h in zip(u,z)];
 return (vv[:2],vv[2:])

def tmul(a,b):
 z=[zero]*(len(a)+len(b)-1)
 for j,x in enumerate(a):
  for k,y in enumerate(b):z[j+k]+=x*y
 return z
def apply(F,U,ids):
 f=[zero]*(1+len(ids))
 for m,c in F.items():
  t=[c]
  for j in ids:t=tmul(t,U[j][0 if m>>j&1 else 1])
  f=[x+y for x,y in zip(f,t)]
 return f
def det(M):
 n=len(M);v=one;s=1;M=[r[:] for r in M]
 for i in range(n-1):
  j=next((j for j in range(i,n) if M[j][i]),None)
  if j==None:return zero
  if i!=j:M[i],M[j]=M[j],M[i];s=-s
  u=M[i][i]
  for j in range(i+1,n):
   for k in range(i+1,n):
    a=M[j][k]*u-M[j][i]*M[i][k];M[j][k],r=divmod(a,v);assert not r
  v=u
 return s*M[-1][-1]
def R3(f,h):return det([[zero]*j+v+[zero]*(2-j) for v in [f,h] for j in range(3)])
def projection(S):
 F=lambda l,r:covariance(S,l,r);u0=([zero,one],[one,zero])
 u2=mov(F([0],[2]),0,2,u0);u3=mov(F([0],[3]),0,3,u0);u1=mov(F([1],[3]),3,1,u3)
 U=[u0,u1,u2,u3];f=apply(F([0],[2,3]),U,[0,2,3]);h=apply(F([0,1],[3]),U,[0,1,3]);res=R3(f,h)
 return f,h,res
