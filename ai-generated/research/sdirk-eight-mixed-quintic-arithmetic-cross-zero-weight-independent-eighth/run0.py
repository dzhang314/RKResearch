from j0_sections import *
from flint import fmpz
def run(p,u,ctrl=None):
 assert fmpz(p).is_prime() and (u**3-4*u*u-u+2)%p==0 and (3*u*u-8*u-1)%p;ts=sorted(int(t) for t,j in nmod_poly([-1,0,2],p).roots() if j==1);assert len(ts)==2 and all(4*t%p for t in ts)
 counts=[]
 for t in ts:
  rs=sorted(roots(p,t));assert len(rs)==3
  for s in rs:counts+=local(p,t,u,s,ctrl)
 print('retained all cubic fourths in both orientations, degree-72 gamma factors, and counted genuine-only residual factors',p,len(counts),sum(1 for f,e,pd,i,v in counts if i),flush=True)
if __name__=='__main__':run(1031,316);run(1129,238)
