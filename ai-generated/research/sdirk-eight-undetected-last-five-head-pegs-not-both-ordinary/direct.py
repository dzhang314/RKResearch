"""Independently impose the labeled match by raw masked moment and three-site/two-missing-site Hankel matrices."""
from head import *
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,nmod_poly
from uncal import mpol
from importlib.util import spec_from_file_location,module_from_spec
orig=ROOT.parent/'sdirk-eight-undetected-five-active-ordinary-noncubic-fifth-eighth/direct.py';sp=spec_from_file_location('ind_ordinary_hankel_mask',orig);scalar=module_from_spec(sp);sp.loader.exec_module(scalar)
def run(fr,re,p,v,i,j):
 base=fq_default_ctx(p,1);P=fq_default_poly_ctx(base);a=base(2+2*v);b=base(2-2*v if fr=='star' else 3+4*v);o=base(0);one=base(1)
 if i>=8 and j>=8:
  if 10 in (i,j):
   t,f,k=(a,b,j) if i==10 else (b,a,i);u=t-f if k==9 else (2-(t-f) if re=='star' else (t-f)/2)
  else:
   n9,n8=(a,b) if i==9 else (b,a);t=(2+n9+n8)/2 if re=='star' else 2*n9-n8;u=t-n9
  d=2-u if re=='star' else 2*u;g=1/(1+t);c=mpol([g*t,g*(t-u),g*(t-d)]);M=[sum((q/(i+j+1) for i,q in enumerate(c)),o) for j in range(5)];H=L.det(base,[[M[i+j] for j in range(3)] for i in range(3)]);assert not H.is_zero() or ((fr,re,i,j)==('arithmetic','arithmetic',9,10) and (1+2*u-u*u).is_zero());return
 e,f,k=(a,b,j) if i<8 else (b,a,i);source=scalar.diag(p,re);M=nmod_poly([0],p);g0=nmod_poly([0,1],p)
 for (g,w,x),q in source.to_dict().items():assert w==0;M+=int(q)*pow(int(e),x,p)*g0**g
 assert M.degree()==(15 if re=='star' else 30) and M.gcd(M.derivative())==1
 for h,l in M.factor()[1]:
  E=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,h.coeffs()))));W=fq_default_poly_ctx(E);w=W.gen();g=E.gen() if h.degree()>1 else E(-int(h[0]));t=1-g;d=2*g-w if re=='star' else 2*w;co=mpol([g*E(int(e))+w*0,t+w*0,t-w,t-d]);a0,b0,c0,d0=[sum((q/(i+j+1) for i,q in enumerate(co)),W.zero()) for j in range(4)];n=(a0*c0-b0*b0).gcd(a0*d0-b0*c0).gcd(b0*d0-c0*c0);assert n.degree()==(2 if re=='star' else 1) and n.gcd(a0).degree()==0
  ff=g*E(int(f));test=(b0-ff*a0) if k<=7 else (t-d-ff if k==8 else (t-w-ff if k==9 else W([t-ff])));assert n.gcd(test).degree()==0
if __name__=='__main__':
 for p,vs in ((20353,(2922,17431)),(28921,(6095,22826))):
  for v,fr,re in itertools.product(vs,('star','arithmetic'),('star','arithmetic')):
   for i,j in itertools.permutations(range(6,11),2):run(fr,re,p,v,i,j)
   print('all 20 ordered physical ordinary placements via independent Hankel and masked first moment',fr,re,p,v,flush=True)
