"""Independently necessary original covariance/five-site square, applied after the six original forbidden divisions."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
import sys,json
from functools import lru_cache
D=Path(__file__).resolve().parent;C=D.parent;old=SourceFileLoader('sixPriorLines',str(C/'sdirk-eight-depth-eight-clean-double-one-six-fibres-impossible/certify.py')).load_module();five=SourceFileLoader('newFivePhysical',str(C/'sdirk-eight-depth-eight-dirty-long-five-site-square/certify.py')).load_module()
from flint import fmpz_mpoly_ctx as ZZ,fmpz_poly as Z,nmod_poly as F
@lru_cache(None)
def pols():
 K=ZZ.get(('g','v','x'));g,v,x=K.gens();src=SourceFileLoader('sixDirtyTrueTrilinear',str(C/'sdirk-eight-depth-eight-clean-double-one-third-not-donor/symbolic.py')).load_module();_,_,_,raw=src.prep();e=src.down(raw[0]);L=K.from_dict({(i,j,0):int(a)for i,j,a in old.raw['L']});div=g**5*v**3*(v-1)**2*(v-2)*L;q,r=divmod(e,div);assert r.is_zero();q=q//(q.content()if q.leading_coefficient()>0 else -q.content());s,_,_=five.rows();assert [z.degrees()for z in(q,s)]==[(9,3,3),(80,49,8)];return q,s
def audit(k,p,g,d,gamma,valid,full):
 f=F(list(map(int,gamma)),p);assert f.degree()==gamma.degree()and not f(g)and f.derivative()(g)
 val=lambda z:int(F(list(map(int,z.numer())),p)(g))*pow(int(z.denom()),-1,p)%p
 assert all(int(z.denom())%p for z in [*d,*valid,*full]);q=F([val(z)for z in d],p);v=F([val(z)for z in valid],p);whole=F([val(z)for z in full],p)
 assert q.degree()==len(d)-1 and whole.degree()==18 and whole==q*v
 a,b=[old.gspec(z,p,g)for z in pols()];assert (a.degrees()[1],b.degrees()[1])==(3,8);P=old.result(a,b,p);r=P%q;assert q.gcd(r).is_one()
 return [p,list(map(int,q)),list(map(int,r))],[p,g,q.degree(),int(q.leading_coefficient()),P.degree()]
def main():
 out=[];T=[]
 for k,s in old.places.items():
  d=old.exact(k);f=old.factors[k];u=old.line(k);m=old.lines[k]['mult'];valid=[old.K([0])]*(m+1);from math import comb
  valid=[comb(m,j)*u**(m-j)%old.K(f)for j in range(m+1)];rs=[]
  for p,g in s:
   j,pr=audit(k,p,g,d,f,valid,old.read('D42'));out.append(j);T.append([k,*pr[:2],j[1],j[2]]);rs.append(pr)
  print(k,'exact removed power',m,'two remaining quotient degrees/leading units/actual x-resultant v degrees',rs,flush=True)
 return out,T
if __name__=='__main__':
 data=main()
 for k,ans in zip(('controls.json','direct-targets.json'),data):
  j=json.dumps(ans,separators=(',',':'))+'\n'
  if '--emit'in sys.argv:(D/k).write_text(j)
  else:assert(D/k).read_text()==j
