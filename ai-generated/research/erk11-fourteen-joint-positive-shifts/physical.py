"""Literal physical replay at the certified center, and rigorous interval guards needed by the symbolic reconstruction."""
from circuit import circuit,ev,pol,moment
from certify import run,I,Q as interval,T,U
from fractions import Fraction as F
from pathlib import Path
from math import factorial,prod
from functools import cache
import json
def cv(s,Q):
 q=F(s);return Q(q.numerator,q.denominator)
def opening(theta,Q):
 data=json.loads(Path(__file__).with_name('opening.json').read_text())
 def read(f):
  def p(a):return ev([cv(v,Q)for v in a],theta)
  return p(f[0])/p(f[1])
 a=[[read(f)for f in r]for r in data['A']];pi=[[read(f)for f in r]for r in data['Pi']];g=[read(f)for f in data['pivots']]
 return a,pi,g
def physical(z,Q,terminal=None):
 r,stuff=circuit(z,Q,terminal);ns,B,W,om,(alpha,beta,lam),_,_,_=stuff;x=ns[1:];xi=x[0];theta=z[-1];sc=xi/theta;Z=Q(0);O=Q(1);lo,pi,guards=opening(theta,Q)
 A=[[sc*a for a in row]for row in lo];pi=[[v/(sc**k)for v in row]for k,row in enumerate(pi)]
 for i in range(1,7):
  ds=[x[i]**(k+1)/Q(k+1)-sum((B[i][j] *x[j]**k for j in range(i)),Z)for k in range(5)]
  low=[sum((ds[k]*pi[k][j]for k in range(5)),Z)for j in range(8)];low[7]+=B[i][0];A.append(low+B[i][1:i])
 rows=[[w[0]]+[Z]*6+w[1:]for w in W[:3]]
 # Independent statement of all 21 equations on actual B, not its reduced solve coefficients.
 def call(w,p):
  f=[ev(p,c)for c in x]
  return sum((w[i+1]*sum((B[i][j]*f[j]for j in range(i)),Z)for i in range(7)),Z)
 F0=[Z,-xi,O]
 H=[([Z]*k)+F0 for k in range(5)]
 L=lambda p:ev(p,alpha)-lam*ev(p,beta)
 lowH=[[(a-ifac*b0)for a,b0 in zip(p,H[0]+[Z]*(len(p)-len(H[0])))]for p in H[1:4] for ifac in [L(p)/L(H[0])]]
 tests=[call(w,p)-moment(p,k+1,0,Q)for k,w in enumerate(W[:3],1)for p in H]
 tests.extend(call(om,h)for h in lowH);tests.extend(call(W[3],h)-moment(h,5,0,Q)for h in lowH)
 assert len(tests)==21 and len(A)==14 and all(len(row)==j for j,row in enumerate(A))
 return A,rows,tests,guards+[L(H[0])]
@cache
def grow(t):
 out={tuple(sorted((*t,())))}
 for j,u in enumerate(t):out|={tuple(sorted((*t[:j],s,*t[j+1:])))for s in grow(u)}
 return out
@cache
def tf(t):return size(t)*prod(map(tf,t))
@cache
def size(t):return 1+sum(map(size,t))
def check():
 box=run();A,B,eq,guards=physical(box,interval);assert all(g.nonzero()for g in guards);assert all(y.lo<=0<=y.hi for y in eq)
 print('all 21 independently reconstructed interval residuals contain zero, and every symbolic opening/extra basis pivot remains nonzero. Equalities follow from the reduced equations, not mere zero containment.')
 import mpmath as mp
 mp.mp.dps=100;Q=lambda n,d=1:mp.mpf(n)/d;z=[Q(i,U)for i in T['center']];A,B,eq,_=physical(z,Q);Z=Q(0)
 layer={()};act={};err=[Z]*3;counts=[];worst=[]
 for n in range(1,9):
  counts.append(len(layer))
  for t in layer:
   v=[prod((act[s][j]for s in t),start=Q(1))for j in range(14)]
   if n<8:act[t]=[sum((x*y for x,y in zip(row,v)),Z)for row in A]
   for k,b in enumerate(B,1):
    r=tf(t)*prod(range(n+1,n+k+1))*sum((x*y for x,y in zip(b,v)),Z)-1;err[k-1]=max(err[k-1],abs(r))
  layer=set().union(*(grow(t)for t in layer))
 print('independent leaf-growth physical normalized residuals on all 200 trees x 3 shifts:',[mp.nstr(y,6)for y in err],'; 21 linear residual max',mp.nstr(max(map(abs,eq)),6))
 print('tree counts:',counts,'; maximum physical A magnitude:',mp.nstr(max(abs(v)for row in A for v in row),10))
 assert counts==[1,1,2,4,9,20,48,115]and max(err)<mp.mpf('1e-80')and max(map(abs,eq))<mp.mpf('1e-85')
if __name__=='__main__':check()
