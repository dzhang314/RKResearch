import runpy,sys,itertools as it
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
B=Path(__file__).resolve().parent
core=runpy.run_path(str(B/'check-dirk14-real-hull-refined.py'))
D6,D5,pol,coeff,poles,bracket,alloc,screen=[core[n] for n in ('D6','D5','pol','coeff','poles','pole_brackets','alloc','screen_enclosed')]
def der(p):return [(len(p)-i-1)*q for i,q in enumerate(p[:-1])]
def R(z):return pol(D5,z)/pol(D6,z)
def Rp(z):return (pol(der(D5),z)*pol(D6,z)-pol(D5,z)*pol(der(D6),z))/pol(D6,z)**2
def div(p,z):
 q=[p[0]]
 for a in p[1:]:q.append(a+z*q[-1])
 assert q.pop()==0
 return q
@lru_cache(None)
def corner(l,r):
 l,r=min(l,r),max(l,r)
 if pol(D6,l)<=0:
  # both positive, l>=.871; crossing lambda6 only.
  tlo=max(r,F(871,1000));thi=max(r,F(872,1000))
  return np.array([q.l for q in poles[:-1]]),np.array([q.h for q in poles[:-1]]),tlo,thi
 d=(r-l)/(R(l)-R(r)) if l!=r else -1/Rp(l)
 t=l+d*R(l)
 T=[F(0)]*8
 for i,c in enumerate(D6):T[i]+=c;T[i+1]-=t*c
 for i,c in enumerate(D5):T[i+2]+=d*c
 Q=div(div(T,l),r)
 br=bracket(Q)
 assert len(br)==5
 return np.array([q.l for q in br]),np.array([q.h for q in br]),t,t
def run(depth):
 stack=[((F(871,1000),F(1),F(871,1000),F(1)),np.arange(len(alloc)),0)]
 total=unresolved=left=0;maxd=0
 cp=runpy.run_path(str(Path(__file__).with_name("rk_interval_checkpoint.py")))["CoverCheckpoint"]("check-dirk14-negative-right-pair.py")
 stack,total,unresolved,left,maxd=cp.load(stack,total,unresolved,left,maxd)
 while stack:
  cp.save(stack,total,unresolved,left,maxd)
  box,ids,d=stack.pop();total+=1
  a,b,c,e=box
  if a>e or pol(D6,b)<=0 or pol(D6,e)<=0:continue
  lo,_,tlo,_=corner(a,c);_,hi,_,thi=corner(b,e)
  E=np.r_[lo,coeff(a).l,coeff(c).l],np.r_[hi,coeff(b).h,coeff(e).h]
  r=screen((tlo,thi,F(0),F(0)),ids,*E)
  if not len(r):maxd=max(maxd,d);continue
  if d==depth:unresolved+=1;left+=len(r);print('LEFT',tuple(map(float,box)),alloc[r].tolist(),flush=True);continue
  if d%2==0:m=(a+b)/2;bs=[(a,m,c,e),(m,b,c,e)]
  else:m=(c+e)/2;bs=[(a,b,c,m),(a,b,m,e)]
  stack.extend((q,r,d+1) for q in bs)
  if total%100==0:print('progress',total,len(stack),unresolved,left,flush=True)
 cp.save(stack,total,unresolved,left,maxd,final=True)
 print('boxes',total,'unresolved',unresolved,'allocations',left,'max depth',maxd)
 return unresolved
if __name__=='__main__':sys.exit(bool(run(int(sys.argv[1]))))
