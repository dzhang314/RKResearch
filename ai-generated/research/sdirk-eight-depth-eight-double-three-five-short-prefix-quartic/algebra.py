from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as M,fmpz_poly as Z,nmod_poly as NP
from functools import lru_cache
import os,json
R=Path(__file__).resolve().parent;w=SourceFileLoader('physicalDoubleCuts',str(R.parent/'sdirk-eight-depth-eight-double-three-five-nonvertical-heads/words.py')).load_module()
T=M.get(('g','u','v'));g,u,v=T.gens();B=M.get(('g','u'));gg,uu=B.gens();z=Z([0,1]);pdir=R/'phase.json'
def by(f):return B.from_dict({(i,j):n for (i,j,k),n in f.to_dict().items() if not k}) if f.degrees()[2]<=0 else None
def uni(f,idx):
 di=f.to_dict();assert all(k[1-idx]==0 for k in di)
 return Z([int(di.get((i,0) if idx==0 else (0,i),0)) for i in range(f.degrees()[idx]+1)])
def primitive(f):return f//f.content()
@lru_cache(None)
def original():
 w.m.old.zero=B.constant(0);w.m.old.one=B.constant(1);W=w.m.q.central('NNN',g,u,v);rr=w.raw(3,g,u,v)[1];ll=w.raw(5,g,v,u)[1]
 assert (W.degrees()[2],rr.degrees()[2],ll.degrees()[2])==(3,3,12)
 # Keep exact factorizations; remove only nonzero integer and the physical g, 3u−2 units.
 tensors=[w.m.theta(3,gg,uu),by(W.resultant(ll,2)),by(W.resultant(rr,2))];series=[]
 for j,t in enumerate(tensors):
  units,fac=t.factor();p=B.constant(units);k=[]
  for f,m in fac:
   p*=f**m
   if f==gg or f==3*uu-2:continue
   assert f.degrees()[0]>0 and f.degrees()[1]>0;k.append(f)
  assert p==t;series.append(k)
 print('three original necessary tensor families, all irreducible bidegrees after only strict g and live 3u−2:',[[tuple(f.degrees()) for f in a]for a in series])
 return series
def results(f,ii,S):
 q=Z(1)
 for t in S:
  rr=uni(t.resultant(f,ii),1-ii);assert not rr.is_zero();q*=primitive(rr)
 return q
def cert():
 import local
 series=original();a=uu
 guards=[a*a-2*a-1,4*a*a+a-2,a**5-9*a**4+14*a**3+16*a**2-6*a-4,2*a**3-8*a*a+a+2,a**3-4*a*a-a+2,a**8-8*a**7+21*a**6-6*a**5-41*a**4+4*a**3+26*a*a-2*a-4]
 for f in guards:
  q,h=[results(f,1,S) for S in series[:2]];assert q.gcd(h).degree()==0
 print('all six actual ratio guard polynomials impossible, by original diagonal-norm Euclid; includes normalized-square denominator and possibly silent second feed')
 quartic=B.from_dict(local.terms());assert quartic.degrees()==(4,4)
 raw=[results(quartic,0,S) for S in series];H=primitive(raw[0].gcd(raw[1]).gcd(raw[2]));out=H.factor();fs=out[1]
 assert len(fs)==3;d=next(f for f,e in fs if f.degree()==150 and e==1);assert H in [z**63*(z-2)**30*d,-z**63*(z-2)**30*d]
 data=dict(f150=list(map(int,d)),quartic=[[list(map(int,k)),int(q)] for k,q in sorted(quartic.to_dict().items())],guardDegrees=[int(f.degrees()[1]) for f in guards])
 s=json.dumps(data,sort_keys=True,separators=(',',':'))+'\n'
 if os.environ.get('RK8_EMIT')=='1':pdir.write_text(s)
 else:assert pdir.read_text()==s
 print('original strict first-ratio projection g eliminated: u^63 (u−2)^30 times single irreducible degree 150; actual regular short ratio lies on the latter')
 return d,quartic,series
if __name__=='__main__':cert()
