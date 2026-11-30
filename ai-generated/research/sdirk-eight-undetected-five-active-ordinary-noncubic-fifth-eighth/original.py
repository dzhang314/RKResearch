"""Full physical-time polynomial envelope over Q[g,y], plus original-field explicitly paid noncubic fifth cores."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(R/'sdirk-eight-undetected-five-active-ordinary-cubic-fifth-eighth'))
from cubic import *
from importlib.util import spec_from_file_location,module_from_spec
spec=spec_from_file_location('original_undetected_fifth',R/'sdirk-eight-undetected-five-active-silent-fourth-eighth/source.py');O=module_from_spec(spec);spec.loader.exec_module(O)
def divq(a,b):
 q,r=divmod(a,b);assert not r and q*b==a;return q
@lru_cache(None)
def physK():
 G=gg;x=1-G;N=G*yy;z=rr
 a,b=[el(q,iY) for q in (N,x)];ls=[divq(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3],N-x) for i in range(3)];phi=sum(h*j for h,j in zip(ls,el(z,iY)));K=divq(phi,(z-N)*(z-x));assert cz(K,3,3)==ls[0];return K
@lru_cache(None)
def projections(re):
 K=physK();a=cz(K,3,3);x=1-gg;Z=rr
 if re=='star':
  B=-cz(K,3,2)-2*(x-gg)*a;P=sum(cz(K,3,j)*B**j*a**(3-j) for j in range(4));H=divq(P,a**2)
 else:
  q=Az(K,3,x-Z);f=7*cz(q,3,3)*Z**2+3*cz(q,3,2)*Z+cz(q,3,1);P=q.resultant(f,3);H=divq(P,a)
 n=min(e[2] for e in H.to_dict());H=divq(H,gg**n);print('full physical bivariate',re,'mask cubic grades',K.degrees(),'a',a.degrees(),'raw',P.degrees(),'new',H.degrees(),'paid g',n,flush=True);return H

def prepare(fr,re,p,v):
 H=projections(re);ch=O.models(fr);a,b=ch[-2:];a0,b0=O.mod(a,p,v,1),O.mod(b,p,v,1);hh=O.mod(H,p,v,1);surfaces=[O.mod(z,p,v,1) for z in ch];cap=[z.degrees()[2]*H.degrees()[5]+z.degrees()[5]*H.degrees()[2] for z in (a,b)];assert tuple(cap)=={('star','star'):(114,114),('star','arithmetic'):(228,228),('arithmetic','star'):(297,327),('arithmetic','arithmetic'):(594,654)}[fr,re]
 return surfaces,hh,a0,b0,cap
