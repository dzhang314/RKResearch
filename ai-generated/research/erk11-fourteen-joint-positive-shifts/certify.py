#!/usr/bin/env python3
"""Rational dyadic interval, automatic differentiation, Krawczyk / contraction."""
from circuit import circuit
from pathlib import Path
import json
T=json.loads(Path(__file__).with_name('root.json').read_text());B=T['bits'];U=1<<B
class I:
 __slots__=('lo','hi')
 def __init__(self,lo,hi=None):self.lo=lo;self.hi=lo if hi is None else hi
 def __add__(a,b):
  if not isinstance(b,I):return NotImplemented
  return I(a.lo+b.lo,a.hi+b.hi)
 __radd__=__add__
 def __neg__(a):return I(-a.hi,-a.lo)
 def __sub__(a,b):return a+(-b)
 def __rsub__(a,b):return -a+b
 def __mul__(a,b):
  if not isinstance(b,I):return NotImplemented
  v=[x*y for x in (a.lo,a.hi)for y in (b.lo,b.hi)];return I(min(v)//U,-((-max(v))//U))
 __rmul__=__mul__
 def inv(a):
  assert a.lo>0 or a.hi<0,('zero pivot enclosure',a.lo/U,a.hi/U)
  return I((U*U)//a.hi,-((-U*U)//a.lo))
 def __truediv__(a,b):
  if not isinstance(b,I):return NotImplemented
  return a*b.inv()
 def __pow__(a,n):
  y=Q(1)
  for k in range(n):y=y*a
  return y
 def mag(a):return max(abs(a.lo),abs(a.hi))
 def nonzero(a):return a.lo>0 or a.hi<0
def Q(n,d=1):return I(n*U//d,-((-n*U)//d))
class J:
 __slots__=('x','d')
 def __init__(self,x,d):self.x=x;self.d=d
 @staticmethod
 def lift(y):return y if isinstance(y,J)else J(y,[Q(0)]*6)
 def __add__(x,y):
  y=J.lift(y);return J(x.x+y.x,[a+b for a,b in zip(x.d,y.d)])
 __radd__=__add__
 def __neg__(x):return J(-x.x,[-u for u in x.d])
 def __sub__(x,y):return x+-y
 def __rsub__(x,y):return -x+y
 def __mul__(x,y):
  y=J.lift(y);return J(x.x*y.x,[a*y.x+b*x.x for a,b in zip(x.d,y.d)])
 __rmul__=__mul__
 def __truediv__(x,y):
  y=J.lift(y);qi=y.x.inv();z=x.x*qi;return J(z,[(a-z*b)*qi for a,b in zip(x.d,y.d)])
 def __rtruediv__(x,y):return J.lift(y)/x
 def __pow__(x,n):
  y=J.lift(Q(1))
  for i in range(n):y=y*x
  return y
def dot(u,v):return sum((x*y for x,y in zip(u,v)),Q(0))
def run():
 assert B==448
 center=[I(x)for x in T['center']];radius=U>>T['radius_exponent']
 box=[I(x.lo-radius,x.hi+radius)for x in center];M=[[I(v)for v in rr]for rr in T['inverse']]
 r,_=circuit(center,Q);Qj=lambda n,d=1:J.lift(Q(n,d))
 y,det=circuit([J(x,[Q(int(i==j))for j in range(6)])for i,x in enumerate(box)],Qj)
 off=max(dot(row,r).mag()for row in M);sq=max(sum((Q(int(i==j))-dot(row,[u.d[j]for u in y])).mag()for j in range(6))for i,row in enumerate(M))
 print('contraction margin bits: scaled offset',radius.bit_length()-off.bit_length(),'Jacobian defect',U.bit_length()-sq.bit_length(),flush=True)
 assert off<radius//2 and sq<U//2
 ns,high,weights,om,(a,b,lam),arr,targets,coeff=circuit(box,Q)[1];assert len(ns)==8
 assert all((x-y).lo>U//20 or (y-x).lo>U//20 for i,x in enumerate(ns)for y in ns[:i])
 assert all(x.nonzero()for w in weights[:3]for x in w)
 # Guard the true size-six decoder. Its three additional evaluations x1,x2,x3
 # pay H={X(X-xi)P_3: Lambda(X(X-xi)P_3)=0} unless their simultaneous vanishing product is in H.
 xi=ns[1];roots=[ns[2],ns[3],ns[4]]
 def rho(t):
  v=t*(t-xi)
  for z in roots:v=v*(t-z)
  return v
 d0=rho(a)-lam*rho(b)
 assert d0.nonzero()
 print('distinct node separation >1/20; all 24 first-through-third scalar weights nonzero; dense-six three-evaluation determinant guard separated.')
 return box
if __name__=='__main__':run()
