"""Outward-rounded interval screen of a compact positive-coupling hull box."""
import itertools as it
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
import sys
# Every arithmetic operation below uses binary64 outward rounding.
def dn(a):return np.nextafter(a,-np.inf)
def up(a):return np.nextafter(a,np.inf)
class I:
 def __init__(self,l,h=None):self.l=np.asarray(l,dtype=float);self.h=self.l if h is None else np.asarray(h,dtype=float)
 def __add__(a,b):
  b=ii(b);return I(dn(a.l+b.l),up(a.h+b.h))
 __radd__=__add__
 def __neg__(a):return I(-a.h,-a.l)
 def __sub__(a,b):return a+-ii(b)
 def __rsub__(a,b):return ii(b)+-a
 def __mul__(a,b):
  b=ii(b);v=np.stack(np.broadcast_arrays(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h))
  return I(dn(v.min(axis=0)),up(v.max(axis=0)))
 __rmul__=__mul__
 def nz(a):return (a.l>0)|(a.h<0)
def ii(b):return b if isinstance(b,I) else I(b)
def coeff(q):
 f=float(q)
 return I(f if F(f)<=q else dn(f),f if F(f)>=q else up(f))
D6=[F(1),F(0),-F(15,13),F(0),F(45,143),F(0),-F(5,429)]
D5=[F(1),F(0),-F(10,11),F(0),F(5,33),F(0)]
def pol(c,z):
 v=0
 for k in c:v=v*z+k
 return v
def D(z):return pol([coeff(q) for q in D6],z)
@lru_cache(None)
def roots(t,k):
 # Numerical approximations ONLY propose disjoint rational brackets.
 T=[F(0)]*8
 for i,c in enumerate(D6):T[i]+=c;T[i+1]-=t*c
 for i,c in enumerate(D5):T[i+2]-=k*c
 rr=sorted(np.roots([float(c) for c in T]),key=lambda z:z.real)
 assert len(rr)==7
 br=[]
 for r in rr:
  assert abs(r.imag)<1e-8
  r=F(float(r.real)); eps=F(1,2**40)
  while pol(T,r-eps)*pol(T,r+eps)>=0:
   eps*=2
   assert eps<F(1,2**10)
  br.append((r-eps,r+eps))
 assert all(br[i][1]<br[i+1][0] for i in range(6))
 return np.array([coeff(a).l for a,b in br]),np.array([coeff(b).h for a,b in br])
alloc=np.array(list(it.permutations(range(7),4)))
split=np.array([sorted(set(range(7))-set(q)) for q in alloc])
def screen(box,ids):
 t0,t1,k0,k1=box
 corners=[roots(t,k) for t,k in it.product((t0,t1),(k0,k1))]
 lo=np.minimum.reduce([r[0] for r in corners]);hi=np.maximum.reduce([r[1] for r in corners])
 q=alloc[ids];sp=split[ids]
 a,t,x,y=[I(lo[q[:,i]],hi[q[:,i]]) for i in range(4)]
 z=[I(lo[sp[:,i]],hi[sp[:,i]]) for i in range(3)]
 def P(r):return (r-z[0])*(r-z[1])*(r-z[2])
 p2=-z[0]-z[1]-z[2]
 def rec(r,q,m):
  S=P(r)*(q-m);T=-P(q)*(r-m)
  den=2*(r-q)*(r-m)*(q-m)*(q-r)
  C=T-S;B=r*C-S*(q-r)
  B2=den*(-r-q-p2)+B+C*(-5*m+2*r+2*q)
  return C,den,B2,B*den-C*B2
 c,dc,b,r=rec(-1,a,x);v,dv,d,s=rec(1,t,y)
 keep=~(r.nz()|s.nz())
 def B(z):return (z+1)*(z-a)*(dc*z-b)*(z-1)*(z-t)*(dv*z-d)
 E=B(z[0]);J=D(z[0])
 for q in z[1:]:keep &= ~(J*B(q)-E*D(q)).nz()
 keep &= ~(c*J*B(x)-(6*c-dc)*E*D(x)).nz()
 keep &= ~(v*J*B(y)-(6*v-dv)*E*D(y)).nz()
 return ids[keep]
def run(depth,region):
 box=(F(0),F(1,4),F(1,32),F(3,8)) if region=="box" else (F(0),F(1),F(1,64),F(8,13))
 stack=[(box,np.arange(len(alloc)),0)]
 total=0; unresolved=0; maxd=0;nleft=0
 while stack:
  box,ids,d=stack.pop();total+=1
  if region=="triangle" and box[0]+F(13,8)*box[2]>F(63,64):continue
  rest=screen(box,ids)
  if not len(rest):maxd=max(maxd,d);continue
  if d==depth:unresolved+=1;nleft+=len(rest);continue
  a,b,c,e=box
  if d%2==0:
   m=(a+b)/2;bs=[(a,m,c,e),(m,b,c,e)]
  else:
   m=(c+e)/2;bs=[(a,b,c,m),(a,b,m,e)]
  stack.extend((q,rest,d+1) for q in bs)
  if total%1000==0:print('progress',total,len(stack),unresolved,nleft,flush=True)
 print('boxes',total,'unresolved',unresolved,'allocations',nleft,'max excluded depth',maxd)
 return unresolved
if __name__=='__main__':
 region=sys.argv[2] if len(sys.argv)>2 else 'box'
 assert region in ('box','triangle')
 sys.exit(bool(run(int(sys.argv[1]),region)))
