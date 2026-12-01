"""Univariate trailing coefficients, complete common reduction and certified unit opposite leading coefficient."""
from pathlib import Path
from flint import fmpz_mod_mpoly_ctx as M,nmod_poly as F
from functools import reduce
from importlib.machinery import SourceFileLoader
import json,sys,os
R=Path(__file__).resolve().parent;prev=R.parent/'sdirk-eight-depth-nine-source-previous-186-all-ranks-impossible';sys.path.insert(0,str(prev));from incidence import src_checks
lit=SourceFileLoader('independentZeroPhysical',str(prev/'direct.py')).load_module()
d=json.loads((R/'controls.json').read_text());p=d['p'];u=d['u'];Q=M.get(('g','v'),p);g,v=Q.gens();S,ms,_,_=src_checks(p,g,u,v);T=F([0,1],p);A=S.to_dict();lc=F([A.get((i,18),0)for i in range(43)],p);assert lc.degree()==42;z=lc*pow(int(lc.leading_coefficient()),-1,p)
# Detached independent physical verification at a scalar probe not used by the infinity packet.
k=11
def sl(f):
 t=[0]*(f.degrees()[1]+1)
 for (i,j),h in f.to_dict().items():t[j]=(t[j]+pow(k,i,p)*int(h))%p
 return F(t,p)
ss=sl(S);sr=dict(S=list(map(int,ss*pow(int(ss.leading_coefficient()),-1,p))),rows=[list(map(int,sl(f)))for f in ms]);assert lit.probe(p,k,u,sr)==352;print('independent direct physical prefix and cardinal control at',p,k,u,'over 352 literal ratios')
def pu(f):
 a=f.to_dict();assert all(j==0 for i,j in a);return F([a.get((i,0),0)for i in range(f.degrees()[0]+1)],p)
allr=[]
for i in [3,2,1,0]:
 h=pu(S.resultant(ms[i],1));w=h
 assert h.degree()==[23272,23272,20068,16708][i];a,r=divmod(h,T**d['gexp'][i]);assert r.is_zero()and int(a[0])==d['direct'][i]!=0;allr.append(a);print('projected minor',i,'entire order at zero',d['gexp'][i],'first nonzero public residue',int(a[0]))
H=reduce(lambda f,g:f.gcd(g),allr);assert H.degree()==11886;L=H.factor_squarefree()[1];G=F([1],p)
for q,m in L:G*=q
assert G.degree()==644 and G.gcd(G.derivative()).is_one() and G.gcd(z).is_one();quo,rem=divmod(G,z);hh,a,b=rem.xgcd(z);assert hh.is_one()
out=dict(z=list(map(int,z)),radical=list(map(int,G)),groups=[dict(f=list(map(int,f)),e=e)for f,e in L],q=list(map(int,quo)),r=list(map(int,rem)),a=list(map(int,a)),b=list(map(int,b)))
print('entire strict reduced gcd degree 11886; squarefree degree 644; coprime to full opposite-ratio leading coefficient of degree 42')
raw=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n';target=R/'finite.json'
if os.getenv('RK8_EMIT')=='1':target.write_text(raw)
else:assert target.read_text()==raw
