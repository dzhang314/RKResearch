"""Independently normalize all seven physical nodes, the integral, both cofactors
and the slope of the original strict pencil on each whole residue algebra."""
from pathlib import Path
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
from math import prod
import os
from silent import components
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent));f=R/'sdirk-eight-single-vertical-fraction-free-product/pairs.py'
assert sha256(f.read_bytes()).hexdigest()=='329cc58bda7aeb8da960553c2b75c8a3de188cb72e4833b5e6a9dc4dd6fde6a7'
sp=spec_from_file_location('pairs',f);m=module_from_spec(sp);sp.loader.exec_module(m)
def physical(u,p):
 out=[]
 with redirect_stdout(StringIO()):v,a,x,y=m.phase(u,p,lambda nums,U,D:out.extend(nums))
 F=m.Fr;g=F([0,1]);D=m.D
 late=[g*(2 if u==1 else 1),1-y,1-x,1-a,1-g*(1+2*v),1-g*(1+v),1-g]
 nodal=sum(((-1)**j*F(1,8-j)*prod(t)for j in range(8)for t in combinations(late,j)),F(0))
 assert nodal.n==out[20] and nodal.d.gcd(D)==1
 def ev(z):return sum((c*g**i*v**j*a**k for (i,j,k),c in z.d.items()),F(0))
 ts,Hs,U,l,dy,dx=components(u)
 scalar=840*ev(l)**2*ev(dy)*ev(dx)
 h=ev(U);right=scalar*nodal
 assert (scalar.n*scalar.d*h.d*right.d).gcd(D)==1
 assert (h.n*right.d-right.n*h.d)%D==0
 return nodal,scalar,h
if __name__=='__main__':
 for p in (1009,1013,1033):
  for u in (1,2):
   n,s,h=physical(u,p)
   print('phase',u,'prime',p,'ordinal-20 exact projective numerator, physical U=840*strictSlope^2*rowMass*columnMass*seven-node integral, units on all',m.D.degree(),'dimensions')
