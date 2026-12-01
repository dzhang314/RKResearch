"""Independent original rooted-word sections, formal derivatives and actual fourth taps."""
from sources import *
from fibres import begin,fieldgate,sparse
from literal_fourth import phys
from ctypes import CDLL
from fractions import Fraction as Fr
import tempfile
du=SourceFileLoader('rankThreeDirectSections',str(R/'sdirk-eight-depth-nine-simultaneous-rank-loss-impossible/direct.py')).load_module()
jt=SourceFileLoader('rankThreeRationalJets',str(R/'sdirk-eight-depth-nine-quartic-rank-three/jets.py')).load_module()
def original():
 E=du.du.source();r0,r1,w=[pos(du.slices(E[0],E[k]))for k in(1,2,4)];A=r0.context();g,s=A.gens();c=r0.gcd(r1);rows=json.loads((R/'sdirk-eight-depth-nine-rank-loss-three-vertical-curves/controls.json').read_text());v=g**44
 for t,n in zip(rows,(3,2,1)):v*=A.from_dict({(i,j):int(y)for i,j,y in t['C']})**n
 m,rem=divmod(c,v);assert rem.is_zero();m=pos(m);assert m.degrees()==(173,42)and w.degrees()==(368,135);print('literal roots/physical Legendre input; complete 409,384,369 integral gamma sections, entire M/W digests',digest(m),digest(w),flush=True);return E,m,w
def newton(M,W):
 table=[{(-4,1):[(2,4,12)],(11,-10,2):[(Fr(1,2),4,3)],(-2,1):[(Fr(1,2),4,2),(1,1,4)],(23,-14,2):[(1,5,2)],(-3,1):[(Fr(1,2),10,5),(1,3,6)]},{(-2,1):[(1,1,2)]}]
 for inf,slopes in enumerate(((0,),(0,1))):
  leading=[int(i)*(-1 if inf else 1)for i,j in M.to_dict()if j==42];total=min(leading)*135;seen=set();nroots=0
  for s in slopes:
   mc,mg=jt.moment(M,s,inf);wc,wg=jt.moment(W,s,inf);mf,wf=map(jt.stripped,(mg[0],wg[0]));nroots+=mf.degree();total+=mf.degree()*wc
   for h,mul in mf.factor()[1]:
    if not(wf%h).is_zero():continue
    key=tuple(map(int,h));seen.add(key);ls=table[inf][key];assert sum(n for t,n,w in ls)==mul
    for t,n,w in ls:
     t=Fr(t);_,a=jt.jets(mg,t,h);val,b=jt.jets(wg,t,h);assert len(a)-1==n and val==w and jt.coprime(a,b,h);total+=w*n*h.degree()
  assert seen==set(table[inf]) and (nroots,total)==(42,-38269 if inf else 676);print('independent derivative jets, formal',('infinity'if inf else'zero'),nroots,'roots, order',total,flush=True)
def run():
 from grid import grid
 E,M,W=original();newton(M,W);data=json.loads((D/'controls.json').read_text())
 with tempfile.TemporaryDirectory()as dd:
  t=Path(dd);lib=CDLL(str(norm.compile_(t,'fnorm')));gd=CDLL(str(norm.compile_(t,'grid')))
  for row in data:
   p=row['p'];y,m,rs,d,raw=begin(E,M,W,p,lib);assert row['outer']==[sha256(repr(list(map(int,r))).encode()).hexdigest()for r in raw]
   sec=[grid(gd,m,w,p,r)for w,r in zip(rs,raw)];c=fieldgate(p,y,m,rs,d,phys);assert all(c[k]==row[k]for k in('p','d','s','pi'))
   print('entire padded equispaced outer grids',p,sec,'and separate seven-probe true-tap adjugate cubic exclusion of both ordered roots',flush=True)
if __name__=='__main__':run()
