"""Exact algebraic verification of the norm-attaining polynomial fields."""
from fractions import Fraction as Q
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import json,sys,math
@dataclass(frozen=True)
class R2:
 a:Q=Q(0);b:Q=Q(0) # a+b sqrt(2)
 @staticmethod
 def cast(x):return x if isinstance(x,R2)else R2(Q(x),Q(0))
 def __add__(self,x):
  v=R2.cast(x);return R2(self.a+v.a,self.b+v.b)
 __radd__=__add__
 def __neg__(self):return R2(-self.a,-self.b)
 def __sub__(self,x):return self+-R2.cast(x)
 def __rsub__(self,x):return R2.cast(x)+-self
 def __mul__(self,x):
  v=R2.cast(x);return R2(self.a*v.a+2*self.b*v.b,self.a*v.b+self.b*v.a)
 __rmul__=__mul__
 def __str__(self):return str(self.a)+' + '+str(self.b)+' sqrt(2)'
def tup(x):return tuple(tup(v)for v in x)
@cache
def size(t):return 1+sum(map(size,t))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(a,x):return tuple(a*b for b in x)
def main():
 z=json.loads(Path(sys.argv[1]if len(sys.argv)>1 else 'tableaux.json').read_text())
 n=z['grade'];dim=n+1;basis=[tuple(R2(Q(i==j))for j in range(dim))for i in range(dim)];zero=scale(0,basis[0]);f=basis[0];s=R2(Q(0),Q(1,2))
 def J(x):
  out=[R2()]*dim;out[1]=x[0];out[2]=x[1];out[4]=s*(x[2]+x[3]);out[5]=x[4]
  for i in range(5,dim-1):out[i+1]=x[i]
  return tuple(out)
 def B(x,y):
  a,b=x[0],s*(x[2]-x[3]);c,d=y[0],s*(y[2]-y[3])
  out=[R2()]*dim;out[3]=a*c-b*d;out[5]=a*d+b*c
  return tuple(out)
 # Exact partial-isometry certificate: the nonzero rows of J are orthonormal.
 r=[tuple(v)for v in zip(*(J(x)for x in basis))]
 rr=[v for v in r if v!=zero];assert all(dot(v,w)==R2(Q(i==j))for i,v in enumerate(rr)for j,w in enumerate(rr))
 # B arises from two orthonormal projections and complex multiplication.
 v=scale(s,add(basis[2],scale(-1,basis[3])))
 assert dot(v,v)==R2(Q(1)) and dot(v,f)==R2()
 assert B(f,f)==basis[3] and B(f,v)==B(v,f)==basis[5] and B(v,v)==scale(-1,basis[3])
 assert all(B(a,b)==zero for a in basis for b in basis if dot(b,f)==R2() and dot(b,v)==R2())
 assert J(J(f))==basis[2]
 @cache
 def F(t):
  if not t:return f
  if len(t)==1:return J(F(t[0]))
  if len(t)==2:return B(F(t[0]),F(t[1]))
  return zero
 T=[tup(t)for t in z['treeOrderThroughN']if size(tup(t))==n]
 coef=list(map(Q,z['methods']['mixed-sign']['conventionalResidualsGradeN']))
 a=zero
 for c,t in zip(coef,T):a=add(a,scale(c,F(t)))
 assert a==scale(R2(Q(0),Q(2)),basis[-1]) and dot(a,a)==R2(Q(8))
 # Scalar f(0)=f'(0)=f''(0)=1, higher derivatives zero.
 def scalar(t):return 0 if len(t)>2 else math.prod(scalar(v)for v in t)
 pos=sum(Q(c)*scalar(t)for t,c in zip(T,z['methods']['all-positive']['conventionalResidualsGradeN']))
 assert pos==4
 print(json.dumps({'grade':n,'hilbertDimensionMixedSign':dim,'mixedSignSquaredPrincipalNorm':'8','allPositiveSquaredPrincipalNorm':'16',
           'mixedSignPrincipalVector':list(map(str,a)),'partialIsometryRows':len(rr),'complexMultiplicationProjectionExact':True},
           sort_keys=True,indent=1))
if __name__=='__main__':main()
