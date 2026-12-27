"""Exact polynomial identities and stable damped-rotation counterexamples."""
import json,importlib.util
from fractions import Fraction as F
from math import factorial,comb,prod
from pathlib import Path
B=Path(__file__).parent
spec=importlib.util.spec_from_file_location('coverage',B/'two-clock-envelope-check.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
A=json.loads((B.parent/'erk-accuracy-embedded-adaptive'/'tableaux.json').read_text())
def get(name):
 t=A[name];a=[list(map(F,r)) for r in t['A']]
 R=m.poly(a,list(map(F,t['b'])));L=m.poly(a,list(map(F,t['low'])))
 R[0]=L[0]=F(1)
 return R,L,[r-l for r,l in zip(R,L)]
R,L,D=get('DVERK 65')
assert R==[F(1,factorial(k)) for k in range(7)]+[F(1,5400),0]
assert D==[0]*6+[-F(1,2160),F(1,5400),0]
assert F(5400,factorial(6))==F(15,2)<=2*6-1
def check(name,x,y,rmax,lmax,dmax,emin):
 R,L,D=get(name)
 def val(p):
  a=b=F(0)
  for c in reversed(p):a,b=x*a-y*b+c,y*a+x*b
  return a,b
 def sq(v):return sum(u*u for u in v)
 r,l,d=map(val,(R,L,D))
 e=val([F(1,factorial(k)) for k in range(31)])
 assert x<0 and x*x+y*y<16
 eps=F(4**31,factorial(31))
 assert sq(r)<rmax*rmax and sq(l)<lmax*lmax
 assert sq(d)<dmax*dmax
 assert sq(tuple(a-b for a,b in zip(r,e)))>(emin+eps)**2
 return dict(pair=name,real=str(x),imag=str(y),primary_upper=str(rmax),companion_upper=str(lmax),
             difference_upper=str(dmax),true_error_lower=str(emin))
def extrapolation_weights(n,last):
 """Weights on Euler blocks 1..n; prescribe the last block's weight."""
 nodes=[F(1,i) for i in range(1,n)]
 x=F(1,n)
 def lag(i,t):
  return prod((t-y)/(nodes[i]-y) for j,y in enumerate(nodes) if j!=i)
 return [lag(i,0)-last*lag(i,x) for i in range(n-1)]+[last]

def realize(m,a,delta):
 """Return primary/companion weights on the common Euler blocks."""
 a,delta=F(a),F(delta)
 assert m>=2 and a>0 and delta>=0
 w=extrapolation_weights(m+1,F((m+1)**(m+1),factorial(m))/a)
 b=extrapolation_weights(m,F(m**m,factorial(m))*(1+delta/a))+[F(0)]
 return w,b

def check_realization(m,a,delta):
 w,b=realize(m,a,delta)
 for weights,order in ((w,m),(b,m-1)):
  for j in range(order):
   assert sum(v*F(1,n)**j for n,v in enumerate(weights,1))==(j==0)
 def poly(weights):
  return [sum(v*F(comb(n,k),n**k) for n,v in enumerate(weights,1))
          for k in range(m+2)]
 R=poly(w);L=poly(b)
 assert R==[F(1,factorial(k)) for k in range(m+1)]+[1/(a*factorial(m))]
 assert L==[F(1,factorial(k)) for k in range(m)]+[(1+delta/a)/factorial(m),0]
 if a==m+1:assert sum(v*F(1,n)**m for n,v in enumerate(w,1))==0
 if delta==0:assert sum(v*F(1,n)**(m-1) for n,v in enumerate(b,1))==0

def affine_decay():
 """DVERK on y'=-(2+v(t-1/2))y, v=-9/4+x/8, 0<=x<=1."""
 t=A['DVERK 65'];rows=[list(map(F,row)) for row in t['A']]
 n=len(rows);assert n==8
 K=[]
 for row in rows:
  c=sum(row);assert 0<=c<=1
  Y=[F(1)]+[F(0)]*n
  for a,k in zip(row,K):
   Y=[u+a*w for u,w in zip(Y,k)]
  l0=-2+F(9,4)*(c-F(1,2));l1=-(c-F(1,2))/8
  K.append([l0*Y[j]+(l1*Y[j-1] if j else 0) for j in range(n+1)])
 outputs=[]
 for key in ('b','low'):
  w=list(map(F,t[key]))
  p=[F(int(j==0))+sum(a*k[j] for a,k in zip(w,K)) for j in range(n+1)]
  bern=[sum(p[i]*F(comb(j,i),comb(n,i)) for i in range(j+1)) for j in range(n+1)]
  assert all(F(6,100)<b<F(8,100) for b in bern)
  outputs.append(p)
 p,q=outputs
 left=p[0]-q[0];right=sum(p)-sum(q)
 assert left==F(39333239,7864320000)
 assert right==-F(132104110883,29353417113600)
 assert left>0>right
 lo=sum(F((-2)**j,factorial(j)) for j in range(14))
 hi=sum(F((-2)**j,factorial(j)) for j in range(13))
 assert F(1353,10000)<lo<hi<F(1354,10000)
 return dict(left_difference=str(left),right_difference=str(right),
             primary_and_companion_bounds=['3/50','2/25'],
             primary_error_lower='553/10000')

if __name__=='__main__':
 print('DVERK identities exact; convexity coefficient condition verified.')
 print('Affine damping zero-signal witness:',affine_decay())
 print(check('Fehlberg 54',-F(1,10),F(3),F(763,1000),F(992,1000),F(479,1000),F(631,1000)))
 print(check('Verner 87',-F(3,2),F(13,5),F(225,1000),F(225,1000),F(651,10**6),F(1411,10**6)))
 for order in range(2,21):
  for a,delta in ((F(order+1),F(0)),(F(2*order),F(0)),
                  (F(25*order,12),F(5*order,12)),(F(2*order+1),F(1))):
   check_realization(order,a,delta)
 print('76 rational embedded extrapolation realizations verified, orders 2..20.')
 for order in (4,8,12,16,20):
  a=F(2*order);delta=F(1)
  w,b=realize(order,a,delta)
  def ordinary(n):
   return [F((-1)**(n-i)*i**(n-1),factorial(i-1)*factorial(n-i))
           for i in range(1,n+1)]
  theta=F(order+1)/a
  assert w==[(1-theta)*v+theta*u for v,u in zip(ordinary(order)+[0],ordinary(order+1))]
  print('output coefficient L1',order,float(sum(map(abs,w))),float(sum(map(abs,b))))
