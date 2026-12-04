"""Check the affine factorization of the regular-side fifth-row determinant."""
from pathlib import Path
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from contextlib import redirect_stdout
from io import StringIO
import os
R=Path(os.environ.get('RK_RESEARCH_DIR',Path(__file__).resolve().parent.parent));f=R/'sdirk-eight-single-vertical-fraction-free-product/pairs.py'
assert sha256(f.read_bytes()).hexdigest()=='329cc58bda7aeb8da960553c2b75c8a3de188cb72e4833b5e6a9dc4dd6fde6a7'
sp=spec_from_file_location('pairs',f);m=module_from_spec(sp);sp.loader.exec_module(m)
def check(phase,p):
 rows=[];base=m.cramer
 def wrap(u,z):
  x=base(u,z);rows.append(x);return x
 m.cramer=wrap
 try:
  with redirect_stdout(StringIO()):v,a,x,_=m.phase(phase,p)
 finally:m.cramer=base
 F=m.Fr;D=m.D;g=F([0,1]);t=g*v;beta=1+2*v-v*v;k=4*v-beta*(2-v);s=3*v-2;adj=m.solve(k,2*t*s)
 N=[[],[t],[2*t-adj,adj],rows[0][1]];c=[g,g+t,g+2*t,a]
 H=m.grade(g,v,c,N)[-1];assert all(not z.n for z in H[:3]);H3=H[3]
 old=m.earlier;old.S=F
 T=old.literal_pencil(g,F(phase),v,a)[2];rr=T[1][0];t00=T[0][0]
 det=rows[1][0];Q=(4*(1+beta)*s-2*(4+beta)*k)*(x-g)+beta*(8*g*k-4*g*s-6*t*s)
 denom=rr*Q+6*beta*k*t00*(x-a)
 left,right=2*k*det,t**3*H3*denom
 assert left.d.gcd(D)==right.d.gcd(D)==denom.n.gcd(D)==1
 assert (left.n*right.d-right.n*left.d)%D==0
 return det,g,v,t,k,H3,denom

def report(phase,p):
 det,g,v,t,k,H3,denom=check(phase,p);D=m.D
 print(phase,p,'exact whole-fibre 2*k*det5=t^3*H3*(rr*Q(x)+6*beta*k*T00*(x-a)); degree',D.degree())
if __name__=='__main__':
 for p in (1009,1013,1033):
  for u in (1,2):report(u,p)
