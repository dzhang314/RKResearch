from pathlib import Path
import sys,hashlib
previous=Path(__file__).resolve().parents[1]/'dirk14-eight-row-five-rough-moving-real-inlet'
assert hashlib.sha256((previous/'SHA256SUMS').read_bytes()).hexdigest()=='b8e7522fed89f63d49f5da808564997fe155c2494c01997ce675bb89be54d2aa'
for line in (previous/'SHA256SUMS').read_text().splitlines():
 digest,name=line.split();assert hashlib.sha256((previous/name).read_bytes()).hexdigest()==digest
sys.path.insert(0,str(previous))
from eightdef import *
import sevenexact as ax
from itertools import permutations,combinations
from functools import lru_cache
from math import prod
@lru_cache(None)
def perms(n):return [(p,(-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n)))for p in permutations(range(n))]
def DT(rows):return sum((sg*prod((rows[i][j]for i,j in enumerate(p)),start=D(O))for p,sg in perms(len(rows))),D(Z))
def make(u,sw):
 a,tt,F,qn,k,p,G,lr,_,_=rig(list(map(D,u)),True);pc=P([z.v for z in p]);xb=P([Z,O]);p0=pc(1-xb);m=u[4]if sw else u[5]
 def eq(q,retain=False):
  th,d,w,e=q;mu=[D(O)]
  for j in range(1,6):mu.append(mu[-1]*j/(j+th))
  pb=[d**j*p0[j]for j in range(5)];v=(1-m)/d
  def advance(t,old):
   den=value(pb,t);r1=-sum((pb[k]*sum((t**j*old[k-j]for j in range(k)),D(Z))for k in range(1,5)),D(Z))/den;nu=[D(Z),r1]
   for i in range(1,6):nu.append(t*nu[-1]+old[i])
   return nu
  M5=advance(w,mu);M6=advance(e,M5);m5=lambda j:[M5[j],mu[j],mu[j+1],M5[j+1]/(j+1)]
  clean=lambda j:[v**j,M6[j],M5[j],M5[j+1],v**(j+1)/(j+1)]
  def mt(j,h1,h2):return [e**(j-1)if h1 else M6[j],M5[j],M5[j+1],e**j/(j+1)if h2 else M6[j+1]/(j+1),M5[j+1]/(j+1)]
  if retain:return pb,v,mu,M5,M6
  return [sum((p*f for p,f in zip(pb,mu[1:])),D(Z)),DT([m5(j)for j in range(1,5)]),DT([clean(j)for j in range(1,6)]),DT([mt(j,True,False)for j in range(1,6)])+DT([mt(j,False,True)for j in range(1,6)])]
 return eq
def certtail(eq,ss):
 v=list(map(nn,ss));ax.WIDTH=4
 def vj(v):
  a=eq([D(z,[O if i==j else Z for j in range(4)])for i,z in enumerate(v)]);return M([[t.v]for t in a]),M([t.d for t in a])
 for k in range(9):
  f,j=vj(v);st=j.solve(f).entries();v=[(u-t).mid()for u,t in zip(v,st)]
 f,J=vj(v);I=M([[q.mid()for q in row]for row in J.tolist()]).inv();rad=A('1e-112');B=[z+A(0,rad)for z in v];fb,jb=vj(B);K=M([[int(i==j)for j in range(4)]for i in range(4)])-I*jb;lip=max(sum(abs(z).upper()for z in row)for row in K.tolist());off=max(abs(x).upper()for x in (I*f).entries());assert off+rad*lip<rad,([float(off),float(lip)]);return B,(off,lip,jb.det())
seed4=['2.03384842564787','.46834079743674','-.297335670797922','.914858154020035']
