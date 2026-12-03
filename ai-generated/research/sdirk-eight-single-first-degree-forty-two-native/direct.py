"""Independent literal physical row residual: only the first old cubic and J, not the second old cubic or a g-resultant."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import combinations,product
from fractions import Fraction
import json,hashlib
from flint import fmpq_poly as Q
R=Path(__file__).resolve().parent;P=R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals'
old=SourceFileLoader('literal',str(P/'direct.py')).load_module();data=json.loads((P/'candidates.json').read_text())
def solve(S,key):
 P0=Q(data['factors'][key]);g=Q([0,1]);zero=Q([]);one=Q([1]);red=lambda u:u%P0
 def moments(ms):
  slots=tuple(i for i,_,_ in ms);v=zero
  for signs,coeff in old.pattern(slots):
   h=red(Q(coeff))
   for fl,(_,num,den) in zip(signs,ms):h=red(h*(-num if fl else den))
   v+=h
  return red(v)
 def cov(l,r):return red(L*moments(l+r)-moments(l)*moments(r))
 L=moments(())
 def row3s(t):
  # t=the displacement at level 1. Evaluate the two literal first feeds s0=0,1.
  x=g+t;y=g+2*t;p=(g**2+2*g*t-t**2)
  # j is the level-2 physical residual, scaled by g^2
  def physical(s):
   AA=[[g,0,0],[t,g,0],[2*t-s,s,g]];h=[g,x,y];dd=[red(sum(a*u for a,u in zip(rr,h))-v*v/2) for rr,v in zip(AA,h)]
   ndd=(2*t-s)*dd[0]+s*dd[1]
   return red(g*g*(y-g)*dd[2]-p*ndd)
  W=moments(((1,x,one),));j0,j1=physical(0),physical(1)
  return red(-(W*j0+2*t*L*(j1-j0))/(t*t))
 def get(t):
  x=g+t;u=(S[0],x,one)
  def take(j):
   k=S[j]-1;return (k,-cov((u,),((k,zero,one),)),cov((u,),((k,one,zero),)))
  c,d=take(2),take(3)
  return cov((u,),(c,d)),row3s(t)
 # The two cubics are evaluated at a finite t, where x1=g+t. Exact four-point Lagrange.
 vals=[get(i) for i in (1,2,3,4)]
 basis=[(4,Fraction(-13,3),Fraction(3,2),Fraction(-1,6)),(-6,Fraction(19,2),-4,Fraction(1,2)),(4,-7,Fraction(7,2),Fraction(-1,2)),(-1,Fraction(11,6),-1,Fraction(1,6))]
 def scal(x):
  x=Fraction(x);return Q([x.numerator])/x.denominator
 pol=[[red(sum((scal(basis[i][j])*vals[i][k] for i in range(4)),zero)) for j in range(4)] for k in range(2)]
 for n in (1,2,3,4):
  assert all(red(sum(c*n**j for j,c in enumerate(v)))==vals[n-1][i] for i,v in enumerate(pol))
 def simple(a):return [t for t in a] if a and not a[-1].is_zero() else simple(a[:-1]) if a else []
 def monic(a):
  u,s,_=a[-1].xgcd(P0);assert u==1 and red(s*a[-1])==1
  return [red(s*t) for t in a]
 def euclid(a,b):
  a,b=simple(a),simple(b)
  while b:
   y=monic(b)
   while len(a)>=len(y):
    d=len(a)-len(y);w=a[-1];a=simple([red(z-w*y[i-d]) if i>=d else z for i,z in enumerate(a)])
   a,b=b,a
  return monic(a)
 # On a true first clock both the literal f and the new row cubic must vanish.
 H=euclid(pol[0],pol[1]);assert len(H)==(2 if key=='d42' else 1)
 if len(H)==1:return None
 x=red(g-H[0]);return hashlib.sha256((';'.join(map(str,x))+';').encode()).hexdigest()
if __name__=='__main__':
 clocks=set();counts=[0,0]
 for S in combinations(range(1,7),4):
  if S[:2]!=(1,2):continue
  k=''.join(map(str,S));active=sorted(set(data['rawResultantFactorization'][k])-{'g','L'})
  for f in active:
   result=solve(S,f)
   if result:clocks.add(result)
   counts[result is not None]+=1
   print(k,f,'literal two-polynomial common finite first clock:',result or 'none')
 assert counts==[13,3] and len(clocks)==1
 print('13 constant gcds and 3 identical linear d42-field gcds; no second projected cubic used')
