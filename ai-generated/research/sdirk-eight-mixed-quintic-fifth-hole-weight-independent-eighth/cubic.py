"""Genuine cubic fifth stage: all literal roots, full-degree diagonals and a true cofactor."""
from fitted import *
import json
src=Path(__file__).resolve().parent.parent/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-fifth-hole';sys.path.insert(0,str(src))
from hole_local import model,uni
sys.path.append(str(src.parent/'sdirk-eight-pure-cubic-weight-independent-silent-eighth'))
from modular_receipt import TR,assemble
from flint import fmpz

def run(p,v,u):
 assert fmpz(p).is_prime() and (2*v*v-1)%p==(u**3-4*u*u-u+2)%p==0 and (4*v)%p and (3*u*u-8*u-1)%p
 X,_,(d2,d1)=model();records=[];s0=nmod_poly([-6,18,-9,1],p);ys=sorted((int(r),e) for r,e in s0.roots());assert len(ys)==3 and all(e==1 for _,e in ys)
 for y,_ in ys:
  n,a,b=[uni(z,p,v,u,y) for z in (X,d2,d1)];assert n.degree()==36 and n.gcd(a).degree()==0
  items=[];unit=int(n.leading_coefficient())
  for f,e in n.factor()[1]:
   assert e==1;K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,f.coeffs()))));P=fq_default_poly_ctx(K);g=K.gen() if f.degree()>1 else K(-int(f[0]));val=lambda f:P(list(map(int,f.coeffs())))(g)
   assert not val(a).is_zero() and not g.is_zero();s=-K(y)-val(b)/val(a);tag,det=five(K,g,s,K(y),v,u);assert tag=='honest nodal' and not det.is_zero()
   unit=unit*int((det*val(a)*val(n.derivative())).norm())%p;items.append(f.degree())
  assert sum(items)==36 and unit;records.append((nmod_poly([-y,1],p),unit))
  print('true cubic fifth, full height factors, all five-peg units',p,v,u,y,items,flush=True)
 name='cubic'+('Plus' if v>0 else 'Minus')+('Main' if p==193 else 'Control');assemble(p,s0,records,name,'quinticFifthNodal')
if __name__=='__main__':
 for p,v,u in ((193,167,88),(1129,203,238)):
  for vv in (v,-v):run(p,vv,u)
 print('VECTORS',json.dumps([[p,n,cs] for (p,n,k),cs in sorted(TR.items())],separators=(',',':')))
