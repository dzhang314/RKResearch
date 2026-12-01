"""Complete residue interpolations, using literal words for both orientations and an independent Legendre fit."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import combinations
from flint import nmod_poly as F
import json
R=Path(__file__).resolve().parent;fit=SourceFileLoader('occupiedPhysicalFit',str(R.parent/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/direct.py')).load_module();src=fit.old
def syl(f,h,m,n,p):
 if f.is_zero()or h.is_zero()or(f.degree()<m and h.degree()<n):return 0
 a,b=f.degree(),h.degree();q=int(f.resultant(h))
 if a<m:q*=(-1)**(n*(m-a))*pow(int(h[b]),m-a,p)
 if b<n:q*=pow(int(f[a]),n-b,p)
 return q%p
def trial(j,rec,degree):
 p,u=rec['p'],rec['u'];v=F([0,1],p);poly=[F(x,p)for x in rec['rr']];m=[6,6,6,15];dg=degree;cap=max(dg[i]*m[k]+dg[k]*m[i]for i,k in combinations(range(4),2));scales=[None]*6
 for g in range(1,cap+2):
  a=g*(1+j*u);forward=[src.coefficients(g,u,v,a,t)for t in (0,1)];back=[src.coefficients(g,v,u,t,a)for t in (0,1)]
  for y,z in zip(forward,back):assert z[:2]==y[:2]and z[2]==y[1]-y[2]
  f0,f1=forward;cols=[(a,b-a)for a,b in zip(f0,f1)];h=g**4*v**3*(v-1)**2*(v-2);hs=[]
  for m1,m2 in combinations(cols,2):
   z,rem=divmod(m1[0]*m2[1]-m1[1]*m2[0],h);assert rem.is_zero();hs.append(z)
  hs.append(fit.redQ(g,u,v))
  for t,(i,k) in enumerate(combinations(range(4),2)):
   lhs=syl(hs[i],hs[k],m[i],m[k],p);rhs=int(poly[t](g))
   if not rhs:assert not lhs
   elif scales[t] is None:scales[t]=lhs*pow(rhs,-1,p)%p;assert scales[t]
   else:assert lhs==scales[t]*rhs%p
 assert all(scales);T=F([0,1],p);w=F(rec['source'],p);h=w
 for x in poly[1:]:h=h.gcd(x)
 assert h.is_one();print('both literal chronological orientations and six full residues',j,p,u,'over',cap+1,'distinct gamma values; complete strict common gcd one')
if __name__=='__main__':
 for row in json.loads((R/'controls.json').read_text()):
  for rec in row['places']:trial(row['site'],rec,row['inputG'])
