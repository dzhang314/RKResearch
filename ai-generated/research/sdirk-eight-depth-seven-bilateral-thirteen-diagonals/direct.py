"""Literal rooted-factorial bilateral marks, full finite phase search, shorter paid pairings and independent real counts."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import product
from math import prod
from functools import lru_cache
import json,os
R=Path(__file__).resolve().parent;lit=SourceFileLoader('literal',str(R.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/direct.py')).load_module()
roles=[([0],[2]),([0],[3]),([1],[3]),([0],[2,3]),([0,1],[3])]
def cov(g,x,y,l,r):
 t=[(x,1),(3*x-g,2),(3*y+g-1,2),(y,1)];S=(2,3,4,5)
 def rd(ms):
  slots=tuple(j for j,_ in ms);return sum(lit.hor(q,g)*prod((-u if flag else v) for flag,(_, (u,v)) in zip(flags,ms)) for flags,q in lit.pattern(slots))
 L=rd(());a=tuple((S[k],t[k]) for k in l);b=tuple((S[k]-1,t[k]) for k in r);return L*rd(a+b)-rd(a)*rd(b)
def obs(p,g,x,y):
 rd=lambda w:lit.hor(lit.raw(w),g)%p
 L=rd('AAAAAAA');assert L;F=lambda q:(rd('AACAAAA')-q*rd('AAAAAA'))*pow(L,-1,p)%p
 front=[('AAC',1),('AA',-x),('AAA',-F(x))];rear=[('CAA',-1),('AA',y),('AAA',-F(1-y))]
 return [sum(a*b*rd(v+w+u) for v,a in front for u,b in rear)%p for w in ['', 'A','C']]
def probe(d,p,g):
 def coeff(l,r):
  M=[[cov(g,x,y,l,r)%p for y in range(3)] for x in range(3)]
  def tri(v):d=(v[2]-2*v[1]+v[0])*pow(2,-1,p)%p;return [v[0],(v[1]-v[0]-d)%p,d]
  return list(zip(*(tri(row) for row in zip(*(tri(row) for row in M)))))
 cs=[coeff(l,r) for l,r in roles]
 def ev(M,x,y):return sum(a*pow(x,i,p)*pow(y,j,p) for i,r in enumerate(M) for j,a in enumerate(r))%p
 pairs=[(x,y) for x,y in product(range(p),repeat=2) if all(ev(M,x,y)==0 for M in cs)];res=[(x,y,obs(p,g,x,y)) for x,y in pairs]
 assert len(res)=={5:1,7:2,17:2,28:1}[d] and all((t==[0,0,0])==(d in [7,28]) for x,y,t in res)
 print('literal complete split control',d,p,g,res);return dict(degree=d,p=p,g=g,pairs=res)
def canonical_original():
 # Only here import the primary source to compare coefficients, after constructing the literal evaluation independently.
 V=SourceFileLoader('integer_primary',str(R/'means.py')).load_module()
 for (l,r),m in zip(roles,V.F):
  assert all(max(v[i] for v in m.to_dict())<=M for i,M in enumerate((12,2,2)))
  for g,x,y in product(range(13),range(3),range(3)):assert int(m(g,x,y))==cov(g,x,y,l,r)
 print('full original integer bilateral tensors agree on 13x3x3 grid (actual g degree 12; source bound <=16 checked via exact older raw coefficients)')
if __name__=='__main__':
 # The independent degree bound for each coefficient from two 7-slot reads is 14 before substituting the two mean numerators, hence 16. Test four extra slices as well.
 canonical_original();M=SourceFileLoader('integer_again',str(R/'means.py')).load_module()
 for (l,r),m in zip(roles,M.F):
  for g,x,y in product(range(13,17),range(3),range(3)):assert int(m(g,x,y))==cov(g,x,y,l,r)
 v=[probe(*z) for z in [(5,59,46),(7,61,44),(17,61,27),(28,53,7)]]
 for d in [7,28]:
  a=lit.coeff['d'+str(d)];n=lit.roots(a)[0];q=lit.roots([(-1)**i*t for i,t in enumerate(a)])[0];assert (n,q)==({7:3,28:10}[d],0)
 print('independent Descartes totals 3+10 positive and no negative roots')
 s=json.dumps(v,sort_keys=True,separators=(',',':'))+'\n';j=R/'controls.json'
 if os.environ.get('RK8_EMIT')=='1':j.write_text(s)
 else:assert j.read_text()==s
