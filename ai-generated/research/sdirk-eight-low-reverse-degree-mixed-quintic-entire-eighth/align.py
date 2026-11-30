"""Exact all-coefficient alignment on the only two leading-of-T source cuts; no division by a vanished lead."""
from pathlib import Path
import sys,json
from flint import fmpq_poly as P
r=Path(__file__).resolve().parent.parent
sc=r/'sdirk-eight-mixed-quintic-star-cubic-entire-weight-independent-eighth'
sn=r/'sdirk-eight-mixed-quintic-noncubic-star-entire-weight-independent-eighth'
nf=r/'sdirk-eight-mixed-quintic-noncubic-star-fifth-pivots-weight-independent-eighth'
for f in (sc,sn,nf):sys.path.append(str(f))
from local import cc,co,atu,for_tz,mon,tr,pd,mul
from shape import form
from nc_full_sections import tlinear
from noncubic import noncubic
def material(phase):
 if phase=='cubic':
  es=json.loads((sc/'rational-height-components.json').read_text());ff,= [a for a,e in es if len(a)==28 and a[-1]==205];h=P(ff);_,gs,cols=form();S,T=cols[:2];d,aa,bb=for_tz(T,h)
 else:
  es=json.loads((sn/'terminal-components.json').read_text());ff,=[c['original'] for c in es if tuple(c['key'])==(30,3,449)];h=P(ff);_,gs,cols=noncubic();S,T=cols[:2];d=tlinear(h)
 d=mon(d,h);assert len(d)==2 and d[1]==1;site=-d[0]
 assert T.degrees()[0]==0 and T.degrees()[2]==1 and T.degrees()[4]==2
 mats=[atu(co(T,4,i),h,site,0) for i in range(3)]
 assert all(len(z)<=2 for z in mats) and len(mats[2])==2
 mats=[(z+[P([]),P([])])[:2] for z in mats]
 a,b=mats[2];g,be,v=b.xgcd(h);assert g==1 and b*be+h*v==1
 # No assumption that the true value of a+b*r is a unit. Here it vanishes.
 k=(-a*be)%h;assert ((a+b*k)%h).is_zero()
 for w,z in mats:
  n=w*b-z*a;q,rem=divmod(n,h);assert rem.is_zero() and n==q*h
  assert ((w+z*k)%h).is_zero()
 print('original terminal field',phase,h.degree(),'clock divisor degree one; coefficient pairs exact in Q[t]/h; unique leading-zero shape kills every T coefficient',flush=True)
 return h,site,mats
if __name__=='__main__':
 for ph in ('cubic','noncubic'):
  h,c,m=material(ph);print('max exact coefficient bit size',ph,max(max(int(a.p).bit_length(),int(a.q).bit_length()) for z in [c]+[b for row in m for b in row] for a in z.coeffs()),flush=True)
