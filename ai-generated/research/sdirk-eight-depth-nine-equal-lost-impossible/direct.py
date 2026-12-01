"""Direct arithmetic in Q[g]/f for every f; no backwards projections or numerical root choice."""
from pathlib import Path
from flint import fmpq_poly as QQP
import json,sys
R=Path(__file__).resolve().parent;D=R.parent/'sdirk-eight-depth-nine-equal-lost-eight-candidates';sys.path.insert(0,str(D));import algebraic as a
def tr(f):
 while f and f[-1].is_zero():f.pop()
 return f
class Field:
 def __init__(self,m):
  self.m=QQP(m)/m[-1];self.z=QQP([]);self.i=QQP([1]);self.x=QQP([0,1])%self.m
 def ev(self,p):
  out=[self.z for _ in range(1+p.degrees()[1])];pw=[self.i]
  for j in range(p.degrees()[0]):pw.append(pw[-1]*self.x%self.m)
  for (i,j),v in p.to_dict().items():out[j]=out[j]+int(v)*pw[i]
  return tr(out)
 def monic(self,p):
  if not p:return []
  g,a,b=p[-1].xgcd(self.m);assert g==1;return tr([x*a%self.m for x in p])
 def rem(self,p,q):
  q=self.monic(q);assert q;p=p[:]
  while len(p)>=len(q):
   c=p[-1];k=len(p)-len(q)
   for j,x in enumerate(q):p[j+k]=(p[j+k]-c*x)%self.m
   p=tr(p)
  return p
 def gcd(self,p,q):
  while q:p,q=q,self.rem(p,q)
  return self.monic(p)
 def divlinear(self,p,k):
  v=[p[-1]]
  for c in p[-2:0:-1]:v.append(c+v[-1]*k)
  return v[::-1],p[0]+v[-1]*k
def main():
 info=json.loads((R/'controls.json').read_text());src=json.loads((D/'controls.json').read_text());ph={n:a.build(0,n)for n in [1,-1]}
 for ix,w in enumerate(info):
  K=Field(w['f']);q=K.monic(K.ev(ph[1][2]));assert len(q)==7;exp=[]
  for j in range(3):
   n=0
   while len(q)>1:
    quo,rem=K.divlinear(q,j)
    if not rem.is_zero():break
    q=quo;n+=1
   exp.append(n)
  assert [x*(len(w['f'])-1)for x in exp]==w['exp'];assert len(q)-1==[5,3,5,5,5,5][ix]
  for n in [1,-1]:
   eqs=ph[n][-1];d=src['phases'][str(n)]['masks']
   for m in d.values():
    h=q
    for name in m['names']:h=K.gcd(h,K.ev(eqs[name]))
    assert len(h)==1 and h[0]==1
  print('exact quotient field',w['f'],'physical-axis degree',len(q)-1,'after only original vertical/source divisions; all ten simultaneous ratio gcds are 1')
if __name__=='__main__':main()
