"""Refined positive-coupling interval replay, sharing the original enclosure kernel."""
from pathlib import Path
import runpy
import numpy as np
import sys,itertools as it
from fractions import Fraction as F
core=runpy.run_path(str(Path(__file__).with_name("check-dirk14-real-hull-box.py")))
I,ii,coeff,pol,D6,D5,alloc,split=[core[n] for n in ("I","ii","coeff","pol","D6","D5","alloc","split")]
def take(q,mask):return I(q.l[mask],q.h[mask])
def pole_brackets(C):
 rr=sorted(np.roots([float(c) for c in C]),key=lambda z:z.real)
 br=[]
 for r in rr:
  assert abs(r.imag)<1e-8
  r=F(float(r.real)); eps=F(1,2**40)
  while pol(C,r-eps)*pol(C,r+eps)>=0:
   eps*=2;assert eps<F(1,2**10)
  br.append((r-eps,r+eps))
 assert all(br[i][1]<br[i+1][0] for i in range(len(br)-1))
 return [I(coeff(a).l,coeff(b).h) for a,b in br]
poles=pole_brackets(D6)
def D(z):
 v=ii(1)
 for p in poles:v=v*(z-p)
 return v
def Dp(z):return pol([coeff(q) for q in D5],z)
def roots(t,k):
 if k==0:
  L=np.sort(np.array([q.l for q in poles]+[coeff(t).l]))
  H=np.sort(np.array([q.h for q in poles]+[coeff(t).h]))
  return L,H
 return core["roots"](t,k)
def screen(box,ids):
 t0,t1,k0,k1=box
 corners=[roots(t,k) for t,k in it.product((t0,t1),(k0,k1))]
 lo=np.minimum.reduce([r[0] for r in corners]);hi=np.maximum.reduce([r[1] for r in corners])
 return screen_enclosed(box,ids,lo,hi)
def screen_enclosed(box,ids,lo,hi):
 t0,t1,k0,k1=box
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
 ids=ids[keep]
 if not len(ids):return ids
 a,t,x,y,c,dc,b,v,dv,d=[take(q,keep) for q in (a,t,x,y,c,dc,b,v,dv,d)]
 z=[take(q,keep) for q in z]
 keep=np.ones(len(ids),dtype=bool)
 def B(z):return (z+1)*(z-a)*(dc*z-b)*(z-1)*(z-t)*(dv*z-d)
 E=B(z[0]);J=D(z[0])
 for q in z[1:]:keep &= ~(J*B(q)-E*D(q)).nz()
 keep &= ~(c*J*B(x)-(6*c-dc)*E*D(x)).nz()
 keep &= ~(v*J*B(y)-(6*v-dv)*E*D(y)).nz()
 if not keep.any():return ids[keep]
 # Two independent forms of every cofactor comparison.
 tau=I(coeff(t0).l,coeff(t1).h)
 Bx=c*B(x); Dx=(6*c-dc)*D(x); Px=(6*c-dc)*Dp(x)
 By=v*B(y); Dy=(6*v-dv)*D(y); Py=(6*v-dv)*Dp(y)
 rows=[(B(q),D(q),Dp(q),q) for q in z]+[(Bx,Dx,Px,x),(By,Dy,Py,y)]
 for i,j in it.combinations(range(5),2):
  A,F,G,q=rows[i]; C,H,K,w=rows[j]
  keep &= ~(A*H-C*F).nz()
  keep &= ~(A*(q-tau)*K-C*(w-tau)*G).nz()
 return ids[keep]
def run(depth,region):
 box=(F(0),F(1),F(0),F(1,64)) if region=="zero" else (F(0),F(1),F(1,256),F(8,13))
 if region=="wide":box=(F(0),F(2),F(0),F(2))
 if region=="wide8":box=(F(0),F(8),F(0),F(8))
 stack=[(box,np.arange(len(alloc)),0)]
 total=0; unresolved=0; maxd=0;nleft=0
 cp=runpy.run_path(str(Path(__file__).with_name("rk_interval_checkpoint.py")))["CoverCheckpoint"]("check-dirk14-real-hull-refined.py")
 stack,total,unresolved,maxd,nleft=cp.load(stack,total,unresolved,maxd,nleft)
 while stack:
  cp.save(stack,total,unresolved,maxd,nleft)
  box,ids,d=stack.pop();total+=1
  if region in ("triangle","full") and box[0]+F(13,8)*box[2]>(F(255,256) if region=="triangle" else F(1)):continue
  rest=screen(box,ids)
  if not len(rest):maxd=max(maxd,d);continue
  if d==depth:
   unresolved+=1;nleft+=len(rest);print("LEFT",tuple(map(float,box)),alloc[rest].tolist(),flush=True);continue
  a,b,c,e=box
  if d%2==0:
   m=(a+b)/2;bs=[(a,m,c,e),(m,b,c,e)]
  else:
   m=(c+e)/2;bs=[(a,b,c,m),(a,b,m,e)]
  stack.extend((q,rest,d+1) for q in bs)
  if total%1000==0:print('progress',total,len(stack),unresolved,nleft,flush=True)
 cp.save(stack,total,unresolved,maxd,nleft,final=True)
 print('boxes',total,'unresolved',unresolved,'allocations',nleft,'max excluded depth',maxd)
 return unresolved
if __name__=='__main__':
 region=sys.argv[2] if len(sys.argv)>2 else 'box'
 assert region in ('triangle','full','zero','wide','wide8')
 sys.exit(bool(run(int(sys.argv[1]),region)))
