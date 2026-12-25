"""Exact pole-residue enclosures for negative-coupling bounded-gap triples.
Full mode delegates tiny opposite-pole rectangles to tail mode.
"""
import runpy,sys
from pathlib import Path
from fractions import Fraction as F
import numpy as np,itertools as it
B=Path(__file__).resolve().parent
core=runpy.run_path(str(B/'check-dirk14-real-hull-refined.py'))
I,ii,coeff,poles,alloc,screen=[core[n] for n in ('I','ii','coeff','poles','alloc','screen_enclosed')]
dn=lambda x:np.nextafter(x,-np.inf)
up=lambda x:np.nextafter(x,np.inf)
pl=np.array([p.l for p in poles]);ph=np.array([p.h for p in poles]);P=I(pl,ph)
rho=coeff(F(13,48))*(1-P*P)
def nonneg(x):return I(np.maximum(0,x.l),np.maximum(0,x.h))
def divpos(a,b):
 assert np.all(b.l>0)
 return a*I(dn(1/b.h),up(1/b.l))
def sumI(a):
 v=ii(0)
 for l,h in zip(a.l,a.h):v=v+I(l,h)
 return v
def bounds(box,j):
 a,b,c,d=box[:4]
 L=I(max(coeff(a).l,pl[j]),min(coeff(b).h,ph[j+1]))
 R=I(max(coeff(c).l,pl[j]),min(coeff(d).h,ph[j+1]))
 if L.l>L.h or R.l>R.h:return None
 # normalize weights by distances to the two adjacent poles.
 A=nonneg(L-poles[j])*nonneg(R-poles[j])
 B=nonneg(poles[j+1]-L)*nonneg(poles[j+1]-R)
 ws=[]
 if len(box)==6:
  h=I(coeff(box[4]).l,coeff(box[5]).h)
  for k,p in enumerate(poles):
   q=I(rho.l[k],rho.h[k])
   if k==j:w=h
   elif k==j+1:w=1-h
   else:
    den=(L-p)*(R-p)
    w1=divpos(divpos(q,I(rho.l[j],rho.h[j]))*A*h,den)
    w2=divpos(divpos(q,I(rho.l[j+1],rho.h[j+1]))*B*(1-h),den)
    w=I(max(w1.l,w2.l),min(w1.h,w2.h))
    if w.l>w.h:return None
   ws.append(nonneg(w))
 else:
  for k,p in enumerate(poles):
   q=I(rho.l[k],rho.h[k])
   if k==j:w=q*B
   elif k==j+1:w=q*A
   else:
    den=(L-p)*(R-p);w=divpos(q*A*B,den)
   ws.append(nonneg(w))
 wl=np.array([w.l for w in ws]);wh=np.array([w.h for w in ws])
 lo=[];hi=[]
 for k in range(5):
  # Monotone rational sign envelopes on certified open pole gap.
  # Evaluate using outward rounding at the final lower/upper sign tests.
  lower_w=np.where(np.arange(6)<=k,wl,wh)
  upper_w=np.where(np.arange(6)<=k,wh,wl)
  def value(z,w,p):return np.sum(w/(z-p))
  def sign_interval(z,w,p):
   u=ii(w);den=ii(z)-ii(p)
   if np.any((den.l<=0)&(den.h>=0)):return None
   inv=I(dn(1/den.h),up(1/den.l))
   return sumI(u*inv)
  # ordinary floating bisection only proposes endpoints; verify directed sign.
  l,r=ph[k],pl[k+1]
  for _ in range(24):
   m=(l+r)/2
   if value(m,lower_w,pl)>0:l=m
   else:r=m
  q=sign_interval(l,lower_w,pl);lo.append(l if q is not None and q.l>0 else pl[k])
  l,r=ph[k],pl[k+1]
  for _ in range(24):
   m=(l+r)/2
   if value(m,upper_w,ph)<0:r=m
   else:l=m
  q=sign_interval(r,upper_w,ph);hi.append(r if q is not None and q.h<0 else ph[k+1])
 assert all(a<=b for a,b in zip(lo,hi))
 # same-gap root is between the two designated extremes.
 if L.l>hi[j] or R.h<lo[j]:return None
 lo[j]=max(lo[j],L.l);hi[j]=min(hi[j],R.h)
 if lo[j]>hi[j]:return None
 # weighted mean pole provides tau; use broad enclosure if scale vanishes.
 W=I(wl,wh);S=sumI(W)
 mu=divpos(sumI(W*P),S) if S.l>0 else I(-1,1)
 mu=I(max(-1,mu.l),min(1,mu.h))
 tau=L+R-mu
 # root intervals sorted: insert l,w,r at gap j
 l=np.array(lo[:j]+[L.l,lo[j],R.l]+lo[j+1:]);h=np.array(hi[:j]+[L.h,hi[j],R.h]+hi[j+1:])
 return (F(float(tau.l)),F(float(tau.h)),F(0),F(0)),l,h
def rectangle(j):
 return {2:(F(-2094,10000),F(-2088,10000),F(2088,10000),F(2094,10000)),3:(F(2092,10000),F(2097,10000),F(5914,10000),F(5918,10000)),4:(F(5916,10000),F(5928,10000),F(8713,10000),F(8718,10000))}[j]
def run_tail(depth,j):
 rect=rectangle(j)
 stack=[(rect+(F(0),F(1)),np.arange(len(alloc)),0)]
 total=unresolved=left=0;maxd=0
 while stack:
  box,ids,d=stack.pop();total+=1
  en=bounds(box,j)
  if en is None:continue
  q=screen(en[0],ids,en[1],en[2])
  if not len(q):maxd=max(maxd,d);continue
  if d==depth:unresolved+=1;left+=len(q);print('LEFT',tuple(map(float,box)),alloc[q].tolist(),flush=True);continue
  # prioritize ratio subdivision, because clock rectangle is already tiny
  i=4 if d%4<2 else (d%4-2)*2
  m=(box[i]+box[i+1])/2
  A=list(box);B=list(box);A[i+1]=m;B[i]=m
  stack.extend((tuple(x),q,d+1) for x in (A,B))
  if total%100==0:print('progress',j,total,len(stack),unresolved,left,flush=True)
 print('gap',j,'boxes',total,'unresolved',unresolved,'allocations',left,'depth',maxd)
 return unresolved
def run_full(depth,j):
 br=[(F(-872,1000),F(-871,1000)),(F(-592,1000),F(-591,1000)),(F(-210,1000),F(-209,1000)),(F(209,1000),F(210,1000)),(F(591,1000),F(592,1000)),(F(871,1000),F(872,1000))]
 a,b=br[j][0],br[j+1][1]
 stack=[((a,b,a,b),np.arange(len(alloc)),0)]
 total=unresolved=left=covered=0;maxd=0;T=rectangle(j)
 cp=runpy.run_path(str(Path(__file__).with_name("rk_interval_checkpoint.py")))["CoverCheckpoint"]("check-dirk14-negative-triple-pair.py")
 stack,total,unresolved,left,covered,maxd=cp.load(stack,total,unresolved,left,covered,maxd)
 while stack:
  cp.save(stack,total,unresolved,left,covered,maxd)
  box,ids,d=stack.pop();total+=1
  a,b,c,e=box
  if a>e:continue
  if T[0]<=a<=b<=T[1] and T[2]<=c<=e<=T[3]:covered+=1;continue
  en=bounds(box,j)
  if en is None:continue
  q=screen(en[0],ids,en[1],en[2])
  if not len(q):maxd=max(maxd,d);continue
  if d==depth:unresolved+=1;left+=len(q);print('LEFT',tuple(map(float,box)),alloc[q].tolist(),flush=True);continue
  if d%2==0:m=(a+b)/2;bs=[(a,m,c,e),(m,b,c,e)]
  else:m=(c+e)/2;bs=[(a,b,c,m),(a,b,m,e)]
  stack.extend((x,q,d+1) for x in bs)
  if total%100==0:print('progress',j,total,len(stack),unresolved,left,flush=True)
 cp.save(stack,total,unresolved,left,covered,maxd,final=True)
 print('gap',j,'boxes',total,'unresolved',unresolved,'allocations',left,'depth',maxd,'covered tail boxes',covered)
 return unresolved
if __name__=='__main__':
 depth,j=int(sys.argv[1]),int(sys.argv[2])
 mode=sys.argv[3] if len(sys.argv)>3 else 'full'
 assert j in (2,3,4) and mode in ('full','tail')
 sys.exit(bool(run_tail(depth,j) if mode=='tail' else run_full(depth,j)))
