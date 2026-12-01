"""Independent, degree-determining univariate Sylvester evaluations and original mask-degree guards."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import reduce
from flint import nmod_poly as F
import json
R=Path(__file__).resolve().parent;cc=SourceFileLoader('othercert',str(R/'certify.py')).load_module();prev=SourceFileLoader('localcheck',str(R.parent/'sdirk-eight-depth-nine-equal-lost-eight-candidates/direct.py')).load_module()
def main():
 data=json.loads((R/'controls.json').read_text());E,D,M=cc.build();g,u,_,Q,_=cc.a.build(0,-1)
 for w in data['places']:
  p=w['p'];eu=prev.sitepoly(E,p);targets={'base':w['base'],**w['raw']};orig={'base':D,**M};reduc={}
  for k,v in targets.items():
   coeff=prev.sitepoly(orig[k],p);P=F(v,p);bound=8*orig[k].degrees()[0]+5*orig[k].degrees()[1];assert bound<p
   rows=[]
   for g0 in range(p):
    a=F([y(g0)for y in eu],p);b=F([y(g0)for y in coeff],p)
    if a.degree()!=8 or b.degree()!=len(coeff)-1:continue
    rows.append((g0,int(a.resultant(b))))
    if len(rows)>bound:break
   assert len(rows)>bound
   if k=='base':
    # Primary normalizes the content/sign of the integer base resultant. Obtain its one scalar from a nonzero site.
    h=next(y*pow(int(P(t)),-1,p)%p for t,y in rows if P(t)!=0)
   else:h=1
   assert all(z==h*int(P(t))%p for t,z in rows);reduc[k]=P
  for name,rec in data['x'].items():
   H=reduce(lambda a,b:a.gcd(b),[reduc['base']]+[reduc[k]for k in rec['names']]);assert H==F([0,1],p)**rec['gPower']
  for g0,u0 in [(3,3),(5,6),(7,8)]:
   ev=lambda f:sum(int(c)*pow(g0,i,p)*pow(u0,j,p)for(i,j),c in f.to_dict().items())%p
   prev.actual(p,ev,g0,u0,Q,M,-1)
   assert (ev(M['q4'])-sum(ev(t)*ev(M['S'])**i*pow(2,-i,p)*ev(M['piv'])**(3-i)for i,t in enumerate(Q)))%p==0
  print('degree-determining univariate original resultant replay',p,'all negative/other-scale masks, primal parity norm degree 308 and genuine fourth cubic control')
if __name__=='__main__':main()
