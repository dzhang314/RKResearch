"""Independent truncated bivariate Newton solver using full public unscaled polynomials, not local head recursion."""
from pathlib import Path
import json,sys
from flint import fmpz_mod_mpoly_ctx as M,nmod_poly as F,fq_default_poly_ctx as PR
D=Path(__file__).resolve().parent;reg=D.parent/'sdirk-eight-depth-nine-source-projective-regular-residue-cuts';sys.path.insert(0,str(reg));from places import src_checks,scalar_field
def horizontal(P,c,p,n):
 # Coefficients in gamma after literal V=c+y; keep all through y^(n-1).
 tab=P.to_dict();ng,nv=P.degrees();v=F([c,1],p);x=F([0,1],p);mod=x**n;out=[]
 for i in range(ng+1):
  f=F([tab.get((i,j),0)for j in range(nv+1)],p)
  out.append(list(map(int,f(v)%mod)))
 return out
def run():
 data=json.loads((D/'controls.json').read_text())
 for p,orient in [(1009,440),(1031,559)]:
  B=M.get(('g','v'),p);gx,vx=B.gens();S,df,_,_=src_checks(p,gx,orient,vx)
  for o in data:
   c=o['c'];m=o['orders'][3];n=m+1;Hs=horizontal(S,c,p,n);Hi=horizontal(df[3],c,p,n);tally=0
   for d in o['sections']:
    if d['p']!=p:continue
    f=F(d['f'],p);K,g=scalar_field(f,p);P=PR(K);y=P.gen();yN=y**n
    def hor(z,q,mod):
     r=P(0)
     for t in reversed(z):r=(r*q+t)%mod
     return r
    s=[P(v)for v in Hs];der=[i*z for i,z in enumerate(s)if i];i3=[P(v)for v in Hi];G=P(g);one=y;before=1
    assert hor(s,G,y).is_zero()and not hor(der,G,y).is_zero()
    while before<n:
     after=min(2*before,n);mo=y**after;err=hor(s,G,mo);dd=hor(der,G,mo);zz,inv,_=dd.xgcd(mo);assert zz.degree()==0 and zz[0]==1;G=(G-err*inv)%mo;assert hor(s,G,mo).is_zero();before=after
    val=hor(i3,G,yN);assert val.degree()==m and list(map(int,val[m].to_list()))==d['j3']and (val-P(val[m])*y**m).is_zero();tally+=f.degree()
   assert tally==3;print('complete bivariate Newton specializations at',p,orient,'vertical',c,'degree',tally,'first nonzero raw I3 order',m)
if __name__=='__main__':run()
