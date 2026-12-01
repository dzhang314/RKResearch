"""Original small-curve projection with an independent whole clock Segre companion."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import reduce
from flint import fmpz_mpoly_ctx as ZZ,fmpz_poly as Z,nmod_poly as F,nmod_mpoly_ctx as MM
import json,sys
D=Path(__file__).resolve().parent;R=D.parent;X=SourceFileLoader('smallQSource',str(R/'sdirk-eight-depth-nine-simultaneous-rank-loss-impossible/rank.py')).load_module();V=X.V
def pos(z):
 c=z.content()if z.leading_coefficient()>0 else -z.content();return z//c
def drop(z):return pos(V.A.from_dict({(i,j):a for(i,j,k),a in z.to_dict().items()}))
def input_():
 E,_=X.inputs();Q=ZZ.get(('g','u','v'));g,u,v=Q.gens();co,M=V.q.m.core(g,u,v);h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);S,r=divmod(co[0]*co[3]-co[1]*co[2],168955354770571264*h**3);assert r.is_zero()and S.degrees()==(42,18,18);S=pos(V.symmetric(S));E=[pos(e)for e in E];assert S.degrees()==(42,18,18)and len(S.to_dict())==6610
 rr=drop(E[0].resultant(E[1],2));factors=rr.factor()[1];C=next(a for a,m in factors if a.degrees()==(4,3));assert sorted((s.degrees(),k)for s,k in factors)==[((1,0),1),((1,0),3),((4,3),1),((52,28),1)]
 return E, S, pos(C)
def red(k,w):
 return k.from_dict({ij:int(a)%int(k.modulus())for ij,a in w.to_dict().items()})
def degree(z):return list(map(int,z.degrees()))
def run():
 E,S,C=input_();ws=[drop(E[0].resultant(z,2))for z in E[2:]];assert [degree(x)for x in ws]==[[86,56],[86,51]]
 A=[pos(V.outer(C,z))for z in ws];o=[next(i for i,t in enumerate(x)if t)for x in A];assert [x.degree()for x in A]==[471,453]and o==[6,6];head=A[0].gcd(A[1]);strict=Z(list(head)[6:]);assert head.degree()==273 and strict.degree()==267 and strict[0]
 print('original quartic cofactors and independent whole clock Segre; first two inner degrees (86,56),(86,51); outer degrees 471,453 and original gamma orders 6,6; primitive gcd degree 273, strict degree 267',flush=True)
 def tot(z):return max(j+k for i,j,k in z.to_dict())
 m,n=E[0].degrees()[2],S.degrees()[2];bound=tot(E[0])*n+tot(S)*m-m*n;assert (m,n,bound)==(5,18,144)
 jobs=[]
 for p in(2003,2011):
  K=MM.get(('g','S','P'),p);ee,ss=red(K,E[0]),red(K,S);assert ee.degrees()==E[0].degrees() and ss.degrees()==S.degrees();inner=ee.resultant(ss,2);assert inner.degrees()==(318,144,0)
  B=MM.get(('g','s'),p);w=B.from_dict({(i,j):y for(i,j,k),y in inner.to_dict().items()});c=red(B,C);assert c.degrees()==(4,3);o=c.resultant(w,1);cf=o.to_dict();z=F([int(cf.get((i,0),0))for i in range(o.degrees()[0]+1)],p)
  d=F([int(v%p)for v in strict],p);assert d.degree()==267 and d[0]and d.gcd(z).is_one()
  print(p,'complete inner (318,144), outer degree',z.degree(),'strict original degree, leading unit, constant unit, gcd',d.degree(),int(d.leading_coefficient()),int(d[0]),d.gcd(z).degree(),flush=True)
  jobs.append({'p':p,'d':list(map(int,d)),'z':list(map(int,z)),'w':list(map(int,z%d))})
 return jobs
if __name__=='__main__':
 ys=run();src=json.dumps(ys,separators=(',',':'))+'\n';f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(src)
 else:assert f.read_text()==src
