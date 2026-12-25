"""Directed-rounding projective interval screen for positive-coupling exterior hulls.

Arguments: max depth, tail or full. The tail rectangle is closed; full
is a prospective compact cover. The exponents record the actual
interval numerator's two homogeneous scaling powers.
"""
import runpy
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import numpy as np,itertools as it,sys
core=runpy.run_path(str(Path(__file__).with_name('check-dirk14-real-hull-refined.py')))
I,ii,coeff,pol,D6,D5,alloc,split,poles,bracket=[core[n] for n in ("I","ii","coeff","pol","D6","D5","alloc","split","poles","pole_brackets")]
# Five inner roots from the compactification polynomial. Generate exact
# rational coefficients as bivariate polynomials once.
import sympy as s
compact=runpy.run_path(str(Path(__file__).with_name('check-jacobi-outer-clock-compactification.py')))
Z,u,v,Q=[compact[n] for n in ("Z","u","v","Q")]
qc=[[(i,j,F(c)) for (i,j),c in s.Poly(q,u,v).terms()] for q in s.Poly(Q,Z).all_coeffs()]
@lru_cache(None)
def inner(a,b,same=False):
 # Clamp at the pole boundary by the appropriate exact limiting roots.
 if same:
  if any(z>=F(7,6) or (z>1 and pol(D6,1/z)<0) for z in (a,b)):
   return np.array([q.l for q in poles[:-1]]),np.array([q.h for q in poles[:-1]])
 elif b>=F(7,6) or (b>1 and pol(D6,-1/b)<0):
  return np.array([q.l for q in poles[1:]]),np.array([q.h for q in poles[1:]])
 c=[sum(co*a**i*(-b if same else b)**j for i,j,co in q) for q in qc]
 br=bracket(c)
 assert len(br)==5
 return np.array([q.l for q in br]),np.array([q.h for q in br])
# scaled polynomial numerators per allocation: exponents track independent
# reciprocal outer scales. No division by an interval containing zero.
class H:
 U=V=None
 powers={}
 def __init__(self,i,e=0,f=0):self.i=ii(i);self.e=np.asarray(e);self.f=np.asarray(f)
 def __neg__(a):return H(-a.i,a.e,a.f)
 def __add__(a,b):
  b=hh(b);e=np.maximum(a.e,b.e);f=np.maximum(a.f,b.f)
  return H(a.i*power(H.U,e-a.e)*power(H.V,f-a.f)+b.i*power(H.U,e-b.e)*power(H.V,f-b.f),e,f)
 __radd__=__add__
 def __sub__(a,b):return a+-hh(b)
 def __rsub__(a,b):return hh(b)+-a
 def __mul__(a,b):
  b=hh(b);return H(a.i*b.i,a.e+b.e,a.f+b.f)
 __rmul__=__mul__
 def nz(a):return a.i.nz()
def hh(x):return x if isinstance(x,H) else H(x)
def power(a,n):
 if not np.any(n):return ii(1)
 # use repeated outward multiplies, then select by integer exponent.
 l=np.ones_like(n,dtype=float);h=l.copy()
 pp=H.powers.setdefault(id(a),[ii(1)])
 for i in range(1,int(np.max(n))+1):
  if i==len(pp):pp.append(pp[-1]*a)
  p=pp[i]
  l=np.where(n==i,p.l,l);h=np.where(n==i,p.h,h)
 return I(l,h)
def screen(box,ids,same=False):
 a,b,c,d=box
 if same:
  ilo,ihi=inner(b,d,True)[0],inner(a,c,True)[1]
  lo=np.r_[ilo,1,1];hi=np.r_[ihi,1,1]
 else:
  ilo,ihi=inner(b,c)[0],inner(a,d)[1]
  lo=np.r_[-1,ilo,1];hi=np.r_[-1,ihi,1]
 H.U=I(coeff(a).l,coeff(b).h);H.V=I(coeff(c).l,coeff(d).h);H.powers={}
 def cl(j):return H(I(lo[j],hi[j]),(j==6).astype(int),(j==(5 if same else 0)).astype(int))
 q=alloc[ids];sp=split[ids]
 a,t,x,y=[cl(q[:,i]) for i in range(4)]
 z=[cl(sp[:,i]) for i in range(3)]
 def P(r):return (r-z[0])*(r-z[1])*(r-z[2])
 p2=-z[0]-z[1]-z[2]
 p1=z[0]*z[1]+z[0]*z[2]+z[1]*z[2];p0=-z[0]*z[1]*z[2]
 def rec(r,q,m):
  S=P(r)*(q-m);T=-P(q)*(r-m)
  den=2*(r-q)*(r-m)*(q-m)*(q-r)
  C=T-S;B=r*C-S*(q-r)
  W=-2*(r-m)*((p2+2*r+m)*q*q+(p1-r*r-2*r*m)*q+p0+r*r*m)-2*P(r)*(q-m)
  B2=den*(-r-p2)+B+C*(-5*m+2*r)+q*W
  return C,den,B2,B*den-C*B2
 c,dc,b,r=rec(-1,a,x);v,dv,d,s=rec(1,t,y)
 keep=~(r.nz()|s.nz())
 if not keep.any():return ids[keep]
 ids=ids[keep]
 def restrict(q):
  return H(core["take"](q.i,keep),np.broadcast_to(q.e,keep.shape)[keep],np.broadcast_to(q.f,keep.shape)[keep])
 a,t,x,y,c,dc,b,v,dv,d=[restrict(q) for q in (a,t,x,y,c,dc,b,v,dv,d)]
 z=[restrict(q) for q in z]
 keep=np.ones(len(ids),dtype=bool)
 def B(z):return (z+1)*(z-a)*(dc*z-b)*(z-1)*(z-t)*(dv*z-d)
 def D(z):
  p=hh(1)
  for r in poles:p=p*(z-hh(r))
  return p
 rows=[(B(q),D(q)) for q in z]+[(c*B(x),(6*c-dc)*D(x)),(v*B(y),(6*v-dv)*D(y))]
 for i,j in it.combinations(range(5),2):
  A,F=rows[i];C,G=rows[j]
  keep &= ~(A*G-C*F).nz()
  if not keep.any():break
 return ids[keep]
def run(depth,region):
 # focus on double-infinity corner first, v<=1/8, u<=v.
 box=(F(0),F(1,8),F(0),F(1,8)) if region=="tail" else (F(0),F(1),F(0),F(7,6))
 if region=="combined":box=(F(0),F(1,2),F(0),F(7,6))
 if region=="single":box=(F(0),F(1,64),F(0),F(7,6))
 stack=[(box,np.arange(len(alloc)),0)]
 total=0;unresolved=0;left=0
 cp=runpy.run_path(str(Path(__file__).with_name("rk_interval_checkpoint.py")))["CoverCheckpoint"]("check-dirk14-outer-projective.py")
 stack,total,unresolved,left=cp.load(stack,total,unresolved,left)
 while stack:
  cp.save(stack,total,unresolved,left)
  b,ids,d=stack.pop();total+=1
  if b[0]>b[3]:continue
  rest=screen(b,ids,region=="negative")
  if not len(rest):continue
  if d==depth:
   unresolved+=1;left+=len(rest);print('LEFT',tuple(map(float,b)),alloc[rest].tolist());continue
  a,b,c,e=b
  if d%2==0:m=(a+b)/2;bs=[(a,m,c,e),(m,b,c,e)]
  else:m=(c+e)/2;bs=[(a,b,c,m),(a,b,m,e)]
  stack.extend((q,rest,d+1) for q in bs)
  if total%100==0:print('progress',total,len(stack),unresolved,left,flush=True)
 cp.save(stack,total,unresolved,left,final=True)
 print('boxes',total,'unresolved',unresolved,'allocations',left)
 return unresolved
if __name__=='__main__':
 region=sys.argv[2] if len(sys.argv)>2 else 'tail'
 assert region in ('tail','full','combined','single','negative')
 sys.exit(bool(run(int(sys.argv[1]),region)))
