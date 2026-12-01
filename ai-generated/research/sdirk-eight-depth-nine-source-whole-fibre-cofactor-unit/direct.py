"""Entire projected norm over two split places, alternate real isolation and literal four-minor interpolation."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as F,fmpz_poly as Z
import json,sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
R=Path(__file__).resolve().parent
def load(name,sub):return SourceFileLoader(name,str(R.parent/sub)).load_module()
lite=load('allranksDirect','sdirk-eight-depth-nine-source-previous-186-all-ranks-impossible/direct.py');vx=load('literalDes','sdirk-eight-depth-nine-source-rank-loss-candidate-diagonals/direct.py')
def padded(f,h):
 a,b=f.degree(),h.degree()
 if a<0 or b<0 or (a<12 and b<18):return 0
 return int(f.resultant(h))*(int(f.leading_coefficient())**(18-b)if a==12 else int(h.leading_coefficient())**(12-a))
def main():
 D=json.loads((R/'controls.json').read_text())
 for w in D['images']:
  p=w['p'];n=F(w['N'],p);V=F([0,1],p);us=[int(u)for u,k in F([-1,-2,1],p).roots()if k==1];assert len(us)==2 and p>1837;scale=None
  for g in range(1,1838):
   z=1
   for u in us:
    co=lite.old.qco(g,u,V);h=g**4*u**3*(u-1)**2*(u-2)*V**3*(V-1)**2*(V-2);cs=[q//h for q in co];assert all(t*h==a for t,a in zip(cs,co));S,rem=divmod(cs[0]*cs[3]-cs[1]*cs[2],h);assert rem.is_zero();z=z*padded(cs[0],S)%p
   v=int(n(g))
   if v==0:assert z==0
   elif scale is None:scale=z*pow(v,-1,p)%p;assert scale
   else:assert z==scale*v%p
  print('complete rooted 1837-site original cofactor projection, both source signs:',p,'fixed scale',scale)
 for o,j in zip(D['factors'],D['phases']):
  f=Z(o['f']);assert vx.real(f)==o['count']
  h=lambda a,b:sum(z*a**i*b**(f.degree()-i)for i,z in enumerate(f));assert all(h(*a)*h(*b)<0 for sg,a,b in o['intervals'])
  for w in j['places']:
   for r in w['parts']:assert lite.probe(w['p'],w['g'],r['u'],r)==352
  print('independent dyadic exact count, all original brackets and four full literal incidence orientations:',f.degree(),o['count'])
if __name__=='__main__':main()
