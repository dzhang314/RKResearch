"""Check the physical three-row determinant and its projective normalization at every candidate."""
from pathlib import Path
from importlib.util import module_from_spec,spec_from_file_location
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
import os
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent))
src=R/'sdirk-eight-single-vertical-fraction-free-product/pairs.py'
SHA='329cc58bda7aeb8da960553c2b75c8a3de188cb72e4833b5e6a9dc4dd6fde6a7'
assert sha256(src.read_bytes()).hexdigest()==SHA
spec=spec_from_file_location('pairs',src);pairs=module_from_spec(spec);spec.loader.exec_module(pairs)
def data(u,p):
 old=pairs.cramer;ds=[]
 def take(m,b):
  x=old(m,b);ds.append(x[0]);return x
 pairs.cramer=take
 try:
  with redirect_stdout(StringIO()):v,a,_,_=pairs.phase(u,p)
 finally:pairs.cramer=old
 assert len(ds)==2
 F=pairs.Fr;D=pairs.D
 def eq(x,y):
  x,y=F(x),F(y);assert x.d.gcd(D)==y.d.gcd(D)==1
  return (x.n*y.d-x.d*y.n)%D==0
 g=F([0,1]);t=g*v;beta=1+2*v-v*v;s=3*v-2;k=4*v-beta*(2-v);adj=pairs.solve(k,2*t*s)
 y=a-g;U1=2*t-y;U2=8*t-adj-2*y;V1=2*y-beta*(2*g-t);V2=4*y-2*beta*(2*g-2*t+adj)
 local=U1*V2-U2*V1;gate=(4*(1+beta)*s-2*(4+beta)*k)*y+beta*(8*g*k-4*g*s-6*t*s)
 assert eq(2*ds[0],t*t*local) and eq(k*local,t*gate) and eq(2*k*ds[0],t**3*gate)
 assert ds[0].n.gcd(D)==1 and gate.n.gcd(D)==1
 return ds[0],t,k,gate
if __name__=='__main__':
 for p in (1009,1013,1033):
  for u in (1,2):
   det,t,k,gate=data(u,p)
   print('phase',u,'prime',p,'protected fourth-row determinant numerator',sha256(str(list(map(int,det.n))).encode()).hexdigest()[:18],'agrees with affine clock-gate on full fibre.')
