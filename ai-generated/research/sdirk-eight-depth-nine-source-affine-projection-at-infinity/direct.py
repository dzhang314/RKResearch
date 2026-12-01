"""Independent direct bivariate eliminants of the four public (unscaled) raw incident minors."""
from pathlib import Path
from flint import fmpz_mod_mpoly_ctx as M,nmod_poly as F
from functools import reduce
from importlib.machinery import SourceFileLoader
import json,sys
R=Path(__file__).resolve().parent;prev=R.parent/'sdirk-eight-depth-nine-source-previous-186-all-ranks-impossible';sys.path.insert(0,str(prev));from incidence import src_checks
lit=SourceFileLoader('independentSixSites',str(prev/'direct.py')).load_module()
d=json.loads((R/'controls.json').read_text());p=d['p'];u=d['u'];Q=M.get(('g','v'),p);g,v=Q.gens();S,ms,_,_=src_checks(p,g,u,v);assert S.degrees()==(42,18)
# The independent physical-prefix/cardinal constructor checks complete four univariate
# slices at three g, each at 352 true scalar probes, without the homogeneous formula.
for n in [4,7,9]:
 V=F([0,1],p)
 def slice(P):
  X=P.to_dict();ls=[0]*(P.degrees()[1]+1)
  for (a,b),z in X.items():ls[b]=(ls[b]+int(z)*pow(n,a,p))%p
  return F(ls,p)
 ss=slice(S);rr=dict(S=list(map(int,ss*pow(int(ss.leading_coefficient()),-1,p))),rows=[list(map(int,slice(x)))for x in ms])
 pcount=lit.probe(p,n,u,rr);assert pcount==352
 print('independent literal prefix solves and point cardinals',p,u,n,'four complete slices over',pcount,'probes')
def univ(P):
 tab=P.to_dict();assert all(j==0 for i,j in tab)
 return F([tab.get((i,0),0)for i in range(P.degrees()[0]+1)],p)
hs=[None]*4
for j in [3,2,1,0]:
 assert ms[j].degrees()[1]==d['vg'][j];rr=univ(S.resultant(ms[j],1));assert rr.degree()==d['gs'][j]and int(rr.leading_coefficient())==d['direct'][j];hs[j]=rr
 print('entire bivariate Sylvester projection',j,'degree',rr.degree(),'leading residue',int(rr.leading_coefficient()))
G=reduce(lambda a,b:a.gcd(b),hs);assert G.degree()==13938 and G.gcd(hs[3])==G
print('unreduced four-projection residue gcd degree',G.degree(),'; this is a degree bound in the quadratic base, not a list of characteristic-zero candidate roots')
