"""Exact rational negative-axis coverage for stored decimal coefficients."""
from fractions import Fraction as F
from math import factorial,comb
import json,os,sys
from pathlib import Path
B=Path(__file__).parent
x=list(map(F,(B/'Zhang10.txt').read_text().split()));A=[x[i*(i-1)//2:i*(i+1)//2] for i in range(16)];b=x[120:]
def poly(rows,weights):
 v=[F(1)]*len(rows);out=[F(0)]
 for _ in rows:
  out.append(sum(a*b for a,b in zip(weights,v)));v=[sum(a*b for a,b in zip(r,v)) for r in rows]
 return out
R=poly(A,b);R[0]=1
lo=F(1,10**6);hi=F(os.environ.get("RK_ENVELOPE_RADIUS","4.7"));N=40
# Express polynomial on [0,hi] in Bernstein basis, then subdivide exactly.
def bern(p):
 n=len(p)-1;return [sum(p[j]*hi**j*F(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
def split(v):
 l=[v[0]];r=[v[-1]]
 while len(v)>1:
  v=[(a+b)/2 for a,b in zip(v,v[1:])];l.append(v[0]);r.append(v[-1])
 return l,r[::-1]
def positive(p):
 stack=[(bern(p),0)];seen=0;mincoef=None
 while stack:
  v,depth=stack.pop();seen+=1
  if min(v)>0:
   mincoef=min(v) if mincoef is None else min(mincoef,min(v));continue
  if max(v)<0 or depth>=30:return None,seen
  a,b=split(v);stack.extend([(a,depth+1),(b,depth+1)])
 return mincoef,seen

def check(f):
 rows=A+[list(map(F,r)) for r in f['new_rows']];D=poly(rows,list(map(F,f['difference'])));sgn=1 if D[10]>0 else -1
 # On [lo,hi], absolute normalized nonideal lower-order terms are bounded by this amount.
 small=sum(abs(D[j])*lo**(j-10) for j in range(10))+sum(abs(R[j]-F(1,factorial(j)))*lo**(j-10) for j in range(11))
 # Taylor remainder on the negative real axis is bounded by u**41/41!.
 out=[]
 for sign in (-1,1):
  p=[F(0)]*(N-10+2);p[0]-=small;p[-1]-=F(1,factorial(N+1))
  for j in range(10,len(D)):p[j-10]+=sgn*(-1)**j*D[j]
  for j in range(11,N+1):p[j-10]+=sign*(-1)**j*((R[j] if j<len(R) else 0)-F(1,factorial(j)))
  margin,count=positive(p);out.append(dict(positive=margin is not None,boxes=count,margin=float(margin) if margin is not None else None))
 return dict(clocks=f['clocks'],lower_order_bound=float(small),checks=out)
def counterexample(f,u):
 rows=A+[list(map(F,r)) for r in f['new_rows']]
 D=poly(rows,list(map(F,f['difference'])))
 dd=sum(v*(-u)**j for j,v in enumerate(D))
 p=sum(((R[j] if j<len(R) else 0)-F(1,factorial(j)))*(-u)**j for j in range(N+1))
 upper_gap=(abs(dd)-abs(p)+u**(N+1)/factorial(N+1))/u**10
 return upper_gap

if __name__=='__main__':
 if len(sys.argv)==1:
  sweep=json.loads((B/'two-clock-envelope-sweep.json').read_text())
  for radius,case in sweep.items():
   hi=F(radius);actual=check(case['candidate'])
   assert actual==case['exact_check']
   print(radius,actual)
   if radius in ('1','2'):assert all(a['positive'] for a in actual['checks'])
   else:
    gap=counterexample(case['candidate'],F(26723,10000))
    assert gap<0
    print('Exact counterexample at 2.6723; normalized upper gap:',float(gap))
 else:
  data=json.loads(Path(sys.argv[1]).read_text());out=[check(f) for f in data['checks']]
  print(json.dumps(out,indent=2))
  assert all(a['positive'] for row in out for a in row['checks'])
