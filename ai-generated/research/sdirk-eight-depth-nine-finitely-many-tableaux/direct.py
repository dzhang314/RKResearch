"""Literal axis norms and an independent direct Gaussian-division test in each exceptional side field."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_poly as Z,nmod_poly as F
from fractions import Fraction
import json,hashlib
D=Path(__file__).resolve().parent;lit=SourceFileLoader('ratioFinitePairLiteral',str(D.parent/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/direct.py')).load_module()
def raw(x,u,v):
 q=lit.old.qco(x,u,v);G=lit.redQ(x,u,v);h=x**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);S,t=divmod(q[0]*q[3]-q[1]*q[2],168955354770571264*h**3);assert t.is_zero();return S,G
def curves():
 src=json.loads((D/'controls.json').read_text());rr=[];v=Z([0,1])
 for j,u in enumerate((3,4)):
  vals=[]
  for y in range(2,921):
   s,g=raw(y,u,v);assert (s.degree(),g.degree())==(18,15);vals.append(int(s.resultant(g)))
  f=lit.old.B.interpolate(vals);f=f//f.content()
  if f.leading_coefficient()<0:f=-f
  assert f.degree()==918 and hashlib.sha256(repr(list(map(int,f))).encode()).hexdigest()==src['sha'][j];rr.append(f)
 assert rr[0].gcd(rr[1])==v**24;print('two exact 919-point literal rooted-word/Legendre axes and their complete primitive gcd reproduced')
def side(j,p,s):
 x=F([0,1],p);inv=lambda r:pow(int(r)%p,-1,p);b=(1+2*s-s*s)%p;k=(4*s-b*(2-s))%p;z=[1,b,(-b*(4*s**3-12*s*s+3*s+2)*inv(k))%p];xs=[(1+i*s)%p for i in range(3)]
 D=sum((z[i]*(x-xs[(i+1)%3])*(x-xs[(i+2)%3])*inv((xs[i]-xs[(i+1)%3])*(xs[i]-xs[(i+2)%3]))for i in range(3)),F([],p));U=F([0]+[int(D[i])*inv(i+1)%p for i in range(3)],p)-D;V=(x-1)*inv(b)-int(D[1])*inv(2)-int(D[2])*(1+x+(x-1)*inv(b))*inv(3)
 assert V.degree()==1 and not V(xs[j]);q,r=divmod(U,V);assert r.is_zero()and q.degree()==2 and q[0];c=[1,-20,90,-140,70];m=[[c[i]*int((x**i%q)[j])%p for i in range(5)]for j in range(2)];a,h=[F(l,p)for l in m];assert a.gcd(h).is_one()and max(a.degree(),h.degree())==4;return [p,*m]
def run():
 curves();data=[]
 for j,p,s in [(0,1019,913),(1,1009,72),(2,1009,50)]:
  li=[[-2,1,4],[-4,-6,16,14,-9,1],[2,1,-8,2]][j];f=F(li,p);assert not f(s)and f.derivative()(s);r=side(j,p,s);data.append(r);print('side field degree',len(li)-1,'simple place',p,s,'direct remainder in X of L(gamma X) mod quadratic gives a full-degree strict unit pair')
 if '--emit'in __import__('sys').argv:(D/'gauss-controls.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
 else:assert json.loads((D/'gauss-controls.json').read_text())==data
if __name__=='__main__':run()
