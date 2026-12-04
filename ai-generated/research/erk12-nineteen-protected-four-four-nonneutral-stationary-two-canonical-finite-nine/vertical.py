from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/
        'erk12-nineteen-protected-four-four-nonneutral-stationary-binary-exclusion'))
from ring import *

def sadd(a,b):return [(a[i] if i<len(a) else P())+(b[i] if i<len(b) else P()) for i in range(max(len(a),len(b)))]
def sscale(a,b):return [z*b for z in a]
def smul(a,b):
 z=[P(0)]*(len(a)+len(b)-1)
 for i,u in enumerate(a):
  for j,v in enumerate(b):z[i+j]+=u*v
 return z
def sval(f,x):
 r=P(0)
 for y in f[::-1]:r=r*x+y
 return r
def sj(f):return [P()]+[v/K(i+1) for i,v in enumerate(f)]
def dlin(f,r):
 q=[P(0)]*(len(f)-1);q[-1]=f[-1]
 for j in range(len(q)-2,-1,-1):q[j]=f[j+1]+r*q[j+1]
 assert not f[0]+r*q[0]
 return q
def run(a0,mu,case,tmod):
 U=configure(tmod);a=E(a0);mus=[E(z) for z in mu];mups=[P(z) for z in mus]
 pm=[P(z) for z in monic(mu)];x=[P(0),P(1)];xa=[P(-a),P(1)];t0=a/2
 if case=='first':
  t=P(t0);sig=t;hr=[P(0),P(0),P(2/t0**2),P(-1/t0**3)]
  hu=sval(hr,U);pu=sval(pm,U)
  d2=dlin(sadd(sscale(pm,hu),sscale(hr,-pu)),U)
  mark=sval(pm,t)*hu-pu;invden=hu;sharing=False
 elif case=='distinct':
  t=P(t0);sig=U;z=P(E(T));d2=smul([-t,P(1)],[-z,P(1)])
  mark=sval(pm,sig)-sval(pm,t)*(sig/t0)**2*(2-sig/t0);invden=P(1);sharing=False
 elif case=='repeat':
  t=P(t0);sig=U;d2=smul([-t,P(1)],[-sig,P(1)]);sharing=True;mark=invden=P(1)
 elif case=='double':
  t=U;sig=2*t;d2=smul([-t,P(1)],[-sig,P(1)]);sharing=True;mark=invden=P(1)
 else:
  assert case=='infinity'
  t=P(t0);sig=t;hr=[P(0),P(0),P(2/t0**2),P(-1/t0**3)]
  d2=sadd(pm,sscale(hr,P(t0**3)));assert not d2[-1];d2.pop()
  mark=sval(pm,t)+t0**3;invden=P(1);sharing=False
 if case in ['first','distinct','infinity']:d0=smul(smul(x,x),smul(xa,xa))
 else:d0=smul(d2,smul(x,xa))
 den=pm[0]*a*sig*(sig-a)*mark
 pts=mups+[P(a)]
 if not den or len(d2)!=3 or not d2[2] or not all(sval(d2,v) for v in pts):
  assert case=='infinity'
  return 'empty'
 ds=[sval(d2,v) for v in pts];F2=sj(sj(d0));rows0=[sval(F2,v) for v in pts]
 F=[]
 for i in range(3):
  N=[P(0)]*i+smul(d2,xa)
  qa=sscale(smul(xa,[-sig,P(1)]),N[0]*(sig-a)*mark)
  if not sharing:qa=sadd(qa,sscale(smul(x,xa),sval(N,sig)*invden*pm[0]*a))
  f=sj(sadd(sscale(N,den),sscale(smul(pm,qa),P(-1))))
  F.append([sval(f,v) for v in pts])
 qds=[]
 for i,row in enumerate(pts):
  d=P((-1)**i)
  for j,other in enumerate(pts):
   if j!=i:d*=row-other
  qds.append(d)
 def pf(w):
  w=E(w);raw=[rows0,[f-w*g for f,g in zip(F[1],F[0])],[f-w**2*g for f,g in zip(F[2],F[0])]]
  ns=[]
  for i in range(3):
   b,c,d=[[v for j,v in enumerate(row) if j!=i] for row in raw]
   co=b[0]*(c[1]*d[2]-c[2]*d[1])-b[1]*(c[0]*d[2]-c[2]*d[0])+b[2]*(c[0]*d[1]-c[1]*d[0])
   ns.append(co*qds[i]*ds[i]*(mus[i]-w))
  b,c,d=ns;u,v,w=mus
  return b*c*(u-v)+c*d*(v-w)+d*b*(w-u)
 # clear unavoidable base guard powers from the first gcd; test only true denominators/forbidden clock roots.
 gu=[sig,sig-a,mark,d2[-1],*ds]
 if case=='first':gu.extend([hu,pu])
 g=None;history=[]
 for xv in [0,1,-1,2,-2,3,4]:
  f=pf(xv)
  if g is None:
   g=f
   for v in gu:
    if g and v.d()>0:g=guardcut(g,v)
  else:g=g.gcd(f)
  history.append(g.d())
  if g.d()==0:break
 return history
