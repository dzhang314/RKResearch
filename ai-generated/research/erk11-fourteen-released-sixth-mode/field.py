"""Exact independent early error mode on a doubly exact beta mesh. Q(sqrt(11))."""
from fractions import Fraction as Q
from math import prod,factorial
from functools import cache
import sys
D=51754491375871
class K:
 __slots__=('u','v')
 def __init__(self,u=0,v=0):
  if isinstance(u,K):self.u,self.v=u.u,u.v
  else:self.u,self.v=Q(u),Q(v)
 def __bool__(s):return bool(s.u or s.v)
 def __eq__(s,x):x=K(x);return s.u==x.u and s.v==x.v
 def __add__(s,x):x=K(x);return K(s.u+x.u,s.v+x.v)
 __radd__=__add__
 def __neg__(s):return K(-s.u,-s.v)
 def __sub__(s,x):return s+-K(x)
 def __rsub__(s,x):return K(x)+-s
 def __mul__(s,x):
  x=K(x)
  if not x.v:return K(s.u*x.u,s.v*x.u)
  return K(s.u*x.u+D*s.v*x.v,s.u*x.v+s.v*x.u)
 __rmul__=__mul__
 def __truediv__(s,x):
  x=K(x)
  if not x.v:return K(s.u/x.u,s.v/x.u)
  d=x.u*x.u-D*x.v*x.v;return s*K(x.u/d,-x.v/d)
 def __rtruediv__(s,x):return K(x)/s
 def __repr__(s):return str(s.u) if not s.v else f'({s.u},{s.v})'
class N:
 __slots__=('a','b')
 def __init__(self,a=0,b=0):
  if isinstance(a,N):self.a,self.b=a.a,a.b
  else:self.a,self.b=K(a),K(b)
 def __bool__(s):return bool(s.a or s.b)
 def __eq__(s,t):t=N(t);return s.a==t.a and s.b==t.b
 def __add__(s,t):t=N(t);return N(s.a+t.a,s.b+t.b)
 __radd__=__add__
 def __neg__(s):return N(-s.a,-s.b)
 def __sub__(s,t):return s+-N(t)
 def __rsub__(s,t):return N(t)+-s
 def __mul__(s,t):
  t=N(t)
  if not t.b:return N(s.a*t.a,s.b*t.a)
  if not s.b:return N(s.a*t.a,s.a*t.b)
  return N(s.a*t.a+11*s.b*t.b,s.b*t.a+s.a*t.b)
 __rmul__=__mul__
 def __truediv__(s,t):
  t=N(t);u=t.a*t.a-11*t.b*t.b;return s*N(t.a/u,-t.b/u)
 def __rtruediv__(s,t):return N(t)/s
 def __pow__(s,k):return prod((s for _ in range(k)),start=N(1)) if k>=0 else N(1)/s**(-k)
 def __repr__(s):return str(s.a) if not s.b else f'({s.a}+{s.b}sqrt11)'
def cat(n):
 T=[()];S=[1]
 def rec(k,j=0):
  if k==0:yield ();return
  for i in range(j,len(S)):
   if S[i]>k:break
   for r in rec(k-S[i],i):yield (i,)+r
 for k in range(2,n+1):
  z=list(rec(k-1));T+=z;S+=[k]*len(z)
 return T,S
T,S=cat(9)
def dot(x,y):return sum((a*b for a,b in zip(x,y)if a and b),N(0))
def calc(A,n):
 R=[];J=[]
 for t,k in zip(T,S):
  if k>n:break
  r=[prod((J[j][i]for j in t),start=N(1))for i in range(len(A))]
  R.append(r);J.append([k*dot(a,r)for a in A]if k<n else [])
 return R
def ech(rows):
 p={}
 for vv in rows:
  row=list(vv)
  for j in range(len(row)):
   if row[j]:
    if j not in p:p[j]=[x/row[j]for x in row];break
    a=row[j];row=[x-a*b if b else x for x,b in zip(row,p[j])]
 return p
def solve(X,b):
 n=len(X[0]);p=ech([v+[u]for v,u in zip(X,b)]);assert n not in p and len(p)==n,(n,sorted(p))
 w=[N(0)]*n
 for j in sorted(p,reverse=True):w[j]=p[j][-1]-dot(p[j][j+1:n],w[j+1:])
 return w
def moments(k,n):return N(Q(factorial(n),factorial(n+k+1)))
def setup(parameter=N(0)):
 v=Q(1,3);O=Q(1)
 A=[[],[Q(2,3)],[Q(1,4),Q(3,4)],[O,-3*O,4*O],[-O,6*O,-4*O,O],[v*(4*v*v-13*v+12)/12,-3*v*v*(v-2)/4,v*v*(v-1)/3,-v*v*(v-3)*(v-1)/12,v*v*(v-2)*(v-1)/12],[(4*v**3-27*v*v+38*v-12)/12,-3*v*(v*v-6*v+4)/4,v*(v*v-6*v+2)/3,-v*(v-1)*(v*v-6*v+6)/12,v*(v-4)*(v-1)**2/12,O]]
 A=[[N(t)for t in r]for r in A];C=[sum(r,N(0))for r in A];R=calc(A,6);N5=S.index(6);I=list(range(N5));d=[]
 E=[N(0),0,0,2,1,0,0]
 for i in I:
  k=S[i];j=T.index((i,));raw=R[j];d.append(dot(E,[a-c**k for a,c in zip(raw,C)])/k if k==5 else N(0))
 for i,t in enumerate(T[:len(R)]):
  if S[i]<=5 or len(t)!=1:assert dot(E,[v-c**(S[i]-1) for v,c in zip(R[i],C)])==0
 r3=N(Q(1,2),Q(3,22));sites=[N(0)]+[N(Q(k,6)) for k in range(1,6)]+[1-r3,r3]
 vs=[[a**j for a in sites]for j in range(10)]
 qs={k:solve(vs[:8],[moments(k,j)for j in range(8)])for k in [1,2,3]}
 q=qs[1];assert all(q)
 for k in [1,2,3]:
  assert qs[k]==[a*(1-x)**(k-1)/factorial(k) for a,x in zip(q,sites)]
  for j in range(11-k):assert dot(qs[k],vs[j])==moments(k,j)
 om=[1/prod((x-y for j,y in enumerate(sites)if j!=i),start=N(1))for i,x in enumerate(sites)]
 # first high row fits the seven old columns plus one error variable simultaneously
 Y=[sites[1]**S[i]/S[i]for i in I]
 lower=solve([R[i]+[-d[i]]for i in I],Y);A.append(lower[:-1]);l1=lower[-1];assert l1
 L0=l1*q[1]/(om[1]*sites[1])-parameter*sites[1]
 L=[o*x*(L0+parameter*x)/a for o,x,a in zip(om,sites,q)]
 for k in [1,2,3]:
  for j in range(3):assert dot(qs[k],[x**j*lk for x,lk in zip(sites,L)])==0
 for i in range(2,8):
  x=sites[i];old8=[R[j]+[sites[1]**(S[j]-1)]for j in I]
  b=solve(old8,[x**S[j]/S[j]+L[i]*d[j]for j in I]);A.append(b+[N(0)]*(i-2))
 return A,sites,qs,L
