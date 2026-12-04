from pathlib import Path
import os,sys,hashlib
base=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
src=base/'dirk14-single-defect-sixteen-mark-real-order-twelve'
assert hashlib.sha256((src/'SHA256SUMS').read_bytes()).hexdigest()=='16ca54e4366b94ca507b27e327910feeddd936f634fe4b9c18b10c634ea3478e'
for ent in (src/'SHA256SUMS').read_text().splitlines():
 dig,p=ent.split();assert hashlib.sha256((src/p).read_bytes()).hexdigest()==dig
sys.path.insert(0,str(src))
from tableau import *
from itertools import permutations
def raw(y,f,detail=False):
 # Four consecutive terminal sites; last normalized clock is y=0.
 t=y[2];fk=f[2]
 if 0 in fk:return 0,t*t
 g=t*t/(6*fk)
 def targets(j):
  yi=y[j];fi=f[j];rr=[yi,yi**2/2,yi**3/3+g*fi*yi]
  if j==1:u=sole(M([[v**k for v in y[1:]]for k in range(3)]),rr)
  else:u=[t/2,t/2]
  return [dot(u,[v**3 for v in y[j:]])-yi**4/4,dot(u,[v*z for v,z in zip(y[j:],f[j:])])]
 b2,b3=targets(1),targets(2)
 if 0 in f[1]:return 1,max(abs(z).lower()for z in b2)
 A0=[];B0=[]
 for j in(0,1):
  v18=b2[j]/nz(y[1]*f[1]);v19=b3[j]/nz(t*fk)
  a,b=sole(M([[O,y[1]],[O,t]]),[v18,v19]);A0.append(a);B0.append(b)
 yy=y[0];fz=f[0];tar=[yy,yy**2/2,yy**3/3+g*fz*yy,yy**4/4+fz*yy*(A0[0]+yy*B0[0]),fz*yy*(A0[1]+yy*B0[1])]
 mat=[[v**k for v in y]+[tar[k]]for k in range(4)]+[[a*b for a,b in zip(y,f)]+[tar[4]]]
 return 2,M(mat).det()
def observe():
 m=mset[-1];possible=[(r,F(r)/nz(L(r)))for r in rr]+[(m,Z)];ends=(O,knownz[-1]);ev=[[],[],[]]
 for ids in permutations(range(10),3):
  sites=[possible[j]for j in ids]+[ends];y=[1-t for t,f in sites];f=[z for t,z in sites];k,res=raw(y,f);ev[k].append(abs(res).lower())
 return [(len(row),min(row),max(row))for row in ev]
r,z=known[:6],knownz[:6];r5=[t for i,t in enumerate(r)if i!=2];z5=[v for i,v in enumerate(z)if i!=2]
M3=hull0(mset);K=divmod(T0,M3)[0];m=mset[-1]
am=(K*divmod(M3,X-m)[0]).integral()(O)/nz(M3.derivative()(m));nz(am)
b5=[]
for j in range(3):
 V=fit0(r5,[-d*t**j/t for t,d in zip(r5,z5)]);p=X*(X-s)*V;q=(X-s)*(X**j)
 zero([p(t)+d*q(t)for t,d in zip(r,z)])
 ip=p.integral();a,b=sole(M([[leg[i](t)for i in(6,7)]for t in(Z,s)]),[-ip(Z),-ip(s)]);ip+=a*leg[6]+b*leg[7]
 bf=fit0(r,[-ip(t)/d for t,d in zip(r,z)]);b5.append(bf[5]);zero([ip(t)+d*bf(t)for t,d in zip(r,z)])
for v,(a,b) in zip(b5,[(-109573,-109572),(-82675,-82674),(-62689,-62688)]):assert a<v<b
assert nz(kg*L[4]/G[16]) and F.degree()==7 and L.degree()==4 and T0.degree()==8
print('extra ninth-size annihilator active: the three independently necessary quintic coefficients lie in (-109573,-109572), (-82675,-82674), (-62689,-62688)')
ev=observe();assert [v[0]for v in ev]==[72,72,576]
assert ev[0][1]>A('.877')and ev[1][1]>A('.0105')and ev[2][1]>A('6.796e-11')
print('extra annihilator unused: 72 zero-penultimate marks and 72 zero-antepenultimate marks excluded; remaining 576 terminal determinants have modulus >6.796e-11')
print('all 720 ordered last-four configurations excluded on this fixed geometry and low trace; no unrestricted stage-count conclusion')
