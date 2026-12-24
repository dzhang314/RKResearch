"""Exact interval exclusion of pure-forward complete-origin/terminal-right inventory.

Reuse all positive and negative Jacobi hull covers. Both clock
reflections are evaluated because the primitive placement is asymmetric.
"""
import runpy,sys,itertools as it
from pathlib import Path
from fractions import Fraction as F
import numpy as np
B=Path(__file__).resolve().parent
core=runpy.run_path(str(B/'check-dirk14-real-hull-refined.py'))
I,ii,coeff,alloc,split=[core[n] for n in ('I','ii','coeff','alloc','split')]
def check(a,t,x,y,z):
 p2=-z[0]-z[1]-z[2];p1=z[0]*z[1]+z[0]*z[2]+z[1]*z[2];p0=-z[0]*z[1]*z[2]
 n2=-1-t-x;n1=t+x+x*t;n0=-x*t
 # G / P_L = 6 P_S = theta K'/P_R + 6(1-theta) N0.
 L=[6*(p2-n2),6*(p1-n1),6*(p0-n0)]
 R=[2*t+x-5*y+2,-3*t*x+3*t*y-4*t+4*x*y-3*x+3*y,-2*t*x*y+5*t*x-t*y-2*x*y]
 eq=[L[i]*R[j]-L[j]*R[i] for i,j in it.combinations(range(3),2)]
 # residual root b from U=F'/[(Z+1)(Z-a)].
 b=-6*p2-4*a+4-5*x
 eq += [3*a*b-10*a+15*a*x-3*b+4*b*x-15*x-30*p1,
        a*b-2*a*b*x+5*a*x+2*b*x-30*p0]
 return eq,b
def screen_one(box,ids,lo,hi):
 q=alloc[ids];sp=split[ids]
 a,t,x,y=[I(lo[q[:,i]],hi[q[:,i]]) for i in range(4)]
 z=[I(lo[sp[:,i]],hi[sp[:,i]]) for i in range(3)]
 eq,b=check(a,t,x,y,z)
 keep=(b.l<5)&(b.h>-5)&(y.l<1)&(y.h>-1)&(x.l<1)&(x.h>-1)&(a.h>-1)&(t.l<1)
 keep &= ~((a.l>=1)&(t.h<=-1))
 for e in eq:keep &= ~e.nz()
 return ids[keep]
def screen(box,ids,lo,hi):
 return np.union1d(screen_one(box,ids,lo,hi),screen_one(box,ids,-hi[::-1],-lo[::-1]))
def go(mode,depth):
 # inject the necessary test into the existing root-enclosure driver.
 core['screen'].__globals__['screen_enclosed']=screen
 return core['run'](depth,mode)
mode=sys.argv[1];depth=int(sys.argv[2])
if mode in ('zero','wide8','full'):
 sys.exit(bool(go(mode,depth)))
if mode in ('right','triple','tail'):
 f={'right':'check-dirk14-negative-right-pair.py','triple':'check-dirk14-negative-triple-pair.py','tail':'check-dirk14-negative-triple-pair.py'}[mode]
 p=runpy.run_path(str(B/f));r=p['run'] if mode=='right' else p['run_full' if mode=='triple' else 'run_tail']
 r.__globals__['screen']=screen
 sys.exit(bool(r(depth) if mode=='right' else r(depth,int(sys.argv[3]))))
if mode in ('combined','negative'):
 p=runpy.run_path(str(B/'check-dirk14-outer-projective.py'));r=p['run']
 H,I,coeff,alloc,split,inner=[p[k] for k in ('H','I','coeff','alloc','split','inner')]
 def sc(box,ids,same=False):
  a,b,c,d=box
  if same:ilo,ihi=inner(b,d,True)[0],inner(a,c,True)[1];lo=np.r_[ilo,1,1];hi=np.r_[ihi,1,1]
  else:ilo,ihi=inner(b,c)[0],inner(a,d)[1];lo=np.r_[-1,ilo,1];hi=np.r_[-1,ihi,1]
  H.U=I(coeff(a).l,coeff(b).h);H.V=I(coeff(c).l,coeff(d).h);H.powers={}
  def cl(j):return H(I(lo[j],hi[j]),(j==6).astype(int),(j==(5 if same else 0)).astype(int))
  def one(ref):
   def fn(j):return -cl(6-j) if ref else cl(j)
   a,t,x,y=[fn(alloc[ids][:,i]) for i in range(4)];z=[fn(split[ids][:,i]) for i in range(3)]
   eq,b=check(a,t,x,y,z)
   keep=((b-5).i.l<0)&((b+5).i.h>0)&((y-1).i.l<0)&((y+1).i.h>0)&((x-1).i.l<0)&((x+1).i.h>0)&((a+1).i.h>0)&((t-1).i.l<0)
   keep &= ~(((a-1).i.l>=0)&((t+1).i.h<=0))
   for e in eq:keep &= ~e.nz()
   return ids[keep]
  return np.union1d(one(False),one(True))
 r.__globals__['screen']=sc
 sys.exit(bool(r(depth,mode)))
