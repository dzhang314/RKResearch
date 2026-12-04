from pathlib import Path
import sys,os,hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent));prev=base/'dirk14-singular-tilt-independent-poles-real-order-thirteen';assert hashlib.sha256((prev/'SHA256SUMS').read_bytes()).hexdigest()=='8c3758e3dee30ceb9c35b8059b9e7c67899662824a0113fac139115c2b6b6ab6'
for line in (prev/'SHA256SUMS').read_text().splitlines():
 sha,f=line.split();assert hashlib.sha256((prev/f).read_bytes()).hexdigest()==sha
sys.path.insert(0,str(prev))
from singularscalar import *
from itertools import permutations,combinations
from functools import lru_cache
@lru_cache(None)
def perms(n):return [(p,(-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n)))for p in permutations(range(n))]
def detD(rows):return sum((sg*prod((rows[i][j]for i,j in enumerate(p)),start=D(O))for p,sg in perms(len(rows))),D(Z))
# Interchange the two already certified internal measured labels.
import sys
sw=1; qseed=['.61968148222625','.37962082288279','.93694105952981','.0060512226897583','.2184520431396'];(s,n,m,ja,jb),cert1=cert(scalar,qseed);pm=scalar([D(z)for z in(s,n,m,ja,jb)],True);zz=[rt(pm,z)for z in('.8000515999','.06304334551','.199860346','.4977757325')];old=[s*(1-u),s*u,s];f0=[s**4*oldmark[j]for j in(2,3,4)];lam=f0[-1]/nz(pm(s));p0=pm(1-X)
if sw:n,m=m,n
def sy(z,save=False):
 th,d,w,e=z;mu=[D(O)]
 for j in range(1,6):mu.append(mu[-1]*j/(j+th))
 pb=[d**j*p0[j]for j in range(5)];v=(1-m)/d
 def nextone(w,old):
  den=sum((v*w**k for k,v in enumerate(pb)),D(Z));h=-sum((pb[k]*sum((w**j*old[k-j]for j in range(k)),D(Z))for k in range(1,5)),D(Z))/den;nu=[D(Z),h]
  for j in range(1,6):nu.append(w*nu[-1]+old[j])
  return nu
 mm=nextone(w,mu);nn=nextone(e,mm)
 def m5(j):return [mm[j],mu[j],mu[j+1],mm[j+1]/(j+1)]
 def clean(j):return [v**j,nn[j],mm[j],mm[j+1],v**(j+1)/(j+1)]
 def mat(j,h1,h2):return [e**(j-1)if h1 else nn[j],mm[j],mm[j+1],e**j/(j+1)if h2 else nn[j+1]/(j+1),mm[j+1]/(j+1)]
 if save:return pb,v,mu,mm,nn
 u=[sum((p*y for p,y in zip(pb,mu[1:])),D(Z)),detD([m5(j)for j in range(1,5)]),detD([clean(j)for j in range(1,6)]),detD([mat(j,True,False)for j in range(1,6)])+detD([mat(j,False,True)for j in range(1,6)])]
 return [q.v for q in u],M([q.d for q in u])
seed=['.9886518690013086','.6041708756199164','1.677065983110876','1.260873313957104']
(theta,scale,w5,u6),cert3=cert(sy,seed);c=[D(z)for z in(theta,scale,w5,u6)];pb,v,mu,mm,nn=sy(c,True);v=v.v;pb=P([q.v for q in pb]);mu=[q.v for q in mu];mm=[q.v for q in mm];nn=[q.v for q in nn]
H=[[nn[j],mm[j],mm[j+1],nn[j+1]/(j+1)]for j in range(1,6)];R=[mm[j+1]/(j+1)for j in range(1,6)];ids=max(combinations(range(5),4),key=lambda ix:float(abs(M([H[i]for i in ix]).det())));H4=M([H[j]for j in ids]);co=sole(H4,[R[j]for j in ids]);r=u6+co[-1];zeta=1-scale*r
for j in range(5):
 q=sum((a*b for a,b in zip(H[j],co)),Z)-R[j];assert 0 in q and abs(q)<A('1e-120'),q
def beta6(q):
 km=[Z,q]
 for j in range(1,6):km.append(u6*km[-1]+mm[j])
 return M([[km[j],mm[j],mm[j+1],km[j+1]/(j+1),mm[j+1]/(j+1)]for j in range(1,6)]).det()
qa=nz((beta6(O)+beta6(-O)-2*beta6(Z))/2);K=P([sum((pb[k]*mu[k-j]for k in range(j+1,5)),Z)for j in range(4)])
if __name__=='__main__':
 print('four-dimensional contraction',*[q.str(7)for q in cert3]);print('theta,scale,fifth,sixth,reverse pole,physical pole',*[q.str(13)for q in(theta,scale,w5,u6,r,zeta)]);print('quadratic leading coefficient',qa.str(6),'rank-four primitive minor',H4.det().str(7))
