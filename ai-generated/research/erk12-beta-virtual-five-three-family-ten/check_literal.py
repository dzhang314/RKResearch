"""Independent root-graft exact replay in the literal quadratic field."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt,prod
from pathlib import Path
import gzip,hashlib,json
MOD=None
class F:
 __slots__=('a','b')
 def __init__(x,a=0,b=0):
  if isinstance(a,F):x.a,x.b=a.a,a.b
  elif isinstance(a,list):x.a,x.b=map(Q,a)
  else:x.a,x.b=Q(a),Q(b)
 def __bool__(x):return bool(x.a or x.b)
 def __eq__(x,y):
  y=F(y);return x.a==y.a and x.b==y.b
 def __neg__(x):return F(-x.a,-x.b)
 def __add__(x,y):
  y=F(y);return F(x.a+y.a,x.b+y.b)
 __radd__=__add__
 def __sub__(x,y):return x+-F(y)
 def __rsub__(x,y):return F(y)+-x
 def __mul__(x,y):
  y=F(y);z=x.b*y.b
  return F(x.a*y.a-z*MOD[0],x.a*y.b+x.b*y.a-z*MOD[1])
 __rmul__=__mul__
 def __pow__(x,n):
  assert n>=0
  if not n:return F(1)
  y=x**(n//2)
  return y*y*x if n%2 else y*y
 def __repr__(x):return f"[{x.a}, {x.b}]"

@lru_cache(None)
def n(t):return 1+sum(map(n,t))
def graft(t):
 yield tuple(sorted(t+((),)))
 for j,u in enumerate(t):
  for w in graft(u):
   yield tuple(sorted(t[:j]+(w,)+t[j+1:]))

def cats(p):
 a=[()];T=[]
 for j in range(1,p+1):
  T+=a
  a=sorted({v for u in a for v in graft(u)}) if j<p else []
 return T

def dot(v,w):return sum(a*b for a,b in zip(v,w,strict=True))
def tr(A,p):return [sum(p[i]*A[i][j]for i in range(j+1,len(A)))for j in range(len(A))]
def T(j,x):return sum(x**k for k in range(j+1))*Q(1,(j+1)*(j+2))-x**(j+1)*Q(1,j+2)
def raw(A,S,maxn):
 f={};h={}
 for t in S:
  if n(t)>maxn:break
  f[t]=[prod(h[u][i]for u in t)for i in range(len(A))]
  if n(t)<maxn:h[t]=[n(t)*sum(a*f[t][j]for j,a in enumerate(row))for row in A]
 return f,h
def main():
 global MOD
 src=gzip.decompress(Path(__file__).with_name('literal.json.gz').read_bytes())
 p0=json.loads(src);MOD=list(map(Q,p0['poly']))
 assert len(MOD)==3 and MOD[-1]==1
 disc=MOD[1]**2-4*MOD[0]
 assert disc>0 and (isqrt(disc.numerator)**2!=disc.numerator or isqrt(disc.denominator)**2!=disc.denominator)
 A=[list(map(F,y))for y in p0['A']]
 p,c,R,th=(list(map(F,p0[k]))for k in ('p','c','R','theta'))
 assert len(A)==19 and all(len(row)==i for i,row in enumerate(A))
 assert [sum(row)for row in A]==c
 assert c[9]==Q(3,20) and c[10]==Q(27,100) and A[10][9]==Q(11907,62500)
 assert not any(p[1:6]+[p[9]]) and all(p[:1]+p[6:9]+p[10:])
 assert len({(u.a,u.b)for u in [c[0],c[6]]+c[9:]})==12
 assert not any(tr(A,th))
 assert all(dot(p,[u**j for u in c])==Q(1,(j+1)*(j+2))for j in range(11))
 S=cats(11)
 v,h=raw(A,S,10)
 assert len(v)==1205 and all(dot(p,q)==Q(1,n(t)*(n(t)+1))for t,q in v.items())
 assert all(not dot(th,q)for q in v.values())
 f=[t for t in S if all(n(q)<=5 for q in t)]
 assert len(f)==572
 assert all(dot(p,[prod(h[u][i]for u in t)for i in range(19)])==Q(1,n(t)*(n(t)+1))for t in f)
 assert all(not dot(R,q)for t,q in v.items()if n(t)<=8)
 assert tr(A,p)==[p[i]*T(0,c[i])for i in range(19)]
 for j,k in enumerate((8,7,6),1):
  r=tr(A,[a*x**j for a,x in zip(p,c,strict=True)])
  t=[a*T(j,x)for a,x in zip(p,c,strict=True)]
  assert all(dot(r,u)==dot(t,u)for s,u in v.items()if n(s)<=k)
 assert all(not dot(tr(A,[a*x for a,x in zip(R,c,strict=True)]),q)for s,q in v.items()if n(s)<=6)
 t=tuple([()]*4+[tuple([()]*5)])
 sep=dot(p,[prod(h[u][i]for u in t)for i in range(19)])-Q(1,132)
 assert sep and sep==F(p0['defect'])
 m=tuple([()]*4)
 assert dot(th,[h[m][i]*h[m][i]for i in range(19)])
 print('Independent exact quadratic replay: 1205 p10, 572 p11 flats, 1205 Θ10, 200 R8; actual p and Θ size-eleven separations.')
 print('Raw literal SHA-256',hashlib.sha256(src).hexdigest())
if __name__=='__main__':main()
