from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/
        'erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete'))
from lobatto import K,roots,monic
from polynomial import P0,T,ONE,ZERO

class E:
    __slots__=('v',)
    def __init__(s,v=0):s.v=(v.v if isinstance(v,E) else P0(v).div(E.mod)[1])
    def __add__(a,b):return NotImplemented if isinstance(b,P) else E(a.v+E(b).v)
    __radd__=__add__
    def __neg__(a):return E(-a.v)
    def __sub__(a,b):return NotImplemented if isinstance(b,P) else a+(-E(b))
    def __rsub__(a,b):return E(b)-a
    def __mul__(a,b):return NotImplemented if isinstance(b,P) else E(a.v*E(b).v)
    __rmul__=__mul__
    def __bool__(a):return bool(a.v)
    def __pow__(a,n):
       assert n>=0
       z=E(1)
       while n:
        if n%2:z=z*a
        n//=2
        if n:a=a*a
       return z
    def inv(a):
       aa,bb=E.mod,a.v;u,v=ZERO,ONE
       while bb:
        q,r=aa.div(bb);aa,bb,u,v=bb,r,v,u-q*v
       assert aa.degree()==0
       return E(u/aa.c[0])
    def __truediv__(a,b):return a*E(b).inv()
    def __rtruediv__(a,b):return E(b)*a.inv()
class P:
 __slots__=('c',)
 def __init__(s,f=0):
  if isinstance(f,P):s.c=f.c;return
  a=[E(z) for z in f] if isinstance(f,(list,tuple)) else [E(f)]
  while a and not a[-1]:a.pop()
  s.c=a
 def __bool__(s):return bool(s.c)
 def d(s):return len(s.c)-1
 def __add__(a,b):
  b=P(b)
  return P([(a.c[i] if i<len(a.c) else E(0))+(b.c[i] if i<len(b.c) else E(0)) for i in range(max(len(a.c),len(b.c)))])
 __radd__=__add__
 def __neg__(a):return P([-z for z in a.c])
 def __sub__(a,b):return a+(-P(b))
 def __rsub__(a,b):return P(b)-a
 def __mul__(a,b):
  b=P(b)
  if not a or not b:return P()
  f=[E(0)]*(a.d()+b.d()+1)
  for i,x in enumerate(a.c):
   for j,y in enumerate(b.c):
    f[i+j]+=x*y
  return P(f)
 __rmul__=__mul__
 def __truediv__(a,b):return a*E(b).inv()
 def __pow__(a,n):
  r=P(1)
  while n:
   if n%2:r=r*a
   n//=2
   if n:a=a*a
  return r
 def __call__(f,x):
  z=P(0) if isinstance(x,P) else E(0)
  for a in f.c[::-1]:z=z*x+a
  return z
 def div(a,b):
  b=P(b);assert b
  if not a:return P(),P()
  leading=b.c[-1].inv();f=list(a.c);q=[E(0)]*max(0,a.d()-b.d()+1)
  while len(f)>=len(b.c):
   i=len(f)-len(b.c);val=f[-1]*leading;q[i]=val
   for j,w in enumerate(b.c):f[i+j]-=val*w
   while f and not f[-1]:f.pop()
  return P(q),P(f)
 def mon(a):return a/a.c[-1] if a else a
 def gcd(a,b):
  while b:a,b=b,a.div(b)[1].mon()
  return a.mon()
 def idiv(a,b):
  q,r=a.div(b);assert not r;return q
def Ji(f):return P([0]+[z/K(i+1) for i,z in enumerate(f.c)])
def Dj(f):return P([(i+1)*z for i,z in enumerate(f.c[1:])])
def interp(vals):
 r=P(0)
 for i,(x,y) in enumerate(vals):
  D=P(1)
  for j,(z,b) in enumerate(vals):
   if i!=j:D*=X-z
  r+=D*(y/D(x))
 return r
def guardcut(f,guards):
 while f.d()>0:
  g=f.gcd(guards)
  if g.d()<=0:return f
  f=f.idiv(g)
 return f
def det2(r0,r1):return [u*v2-u2*v for (u,v),(u2,v2) in combinations(zip(r0,r1),2)]
def res(f,g):
 c,b,A=f;d,e,B=g
 return (A*d-c*B)**2-(A*e-b*B)*(b*d-c*e)
def biform(p,h):
 # (p(x)h(y)-h(x)p(y))/(y-x)
 arr=[p*(h.c[i] if h.d()>=i else 0)-h*p.c[i] for i in range(4)]
 q2=arr[3];q1=arr[2]+X*q2;q0=arr[1]+X*q1
 assert not arr[0]+X*q0
 return [q0,q1,q2]

def configure(tmod):
 global X
 E.mod=tmod/tmod.c[-1]
 X=P([0,1])
 return X
