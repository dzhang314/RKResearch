from pathlib import Path
import importlib.util
p=Path(__file__).resolve().parents[1]/'erk12-nineteen-protected-four-four-nonneutral-stationary-ninth-commutator'/'check.py'
sp=importlib.util.spec_from_file_location('early',p);early=importlib.util.module_from_spec(sp);sp.loader.exec_module(early)
from itertools import combinations
setup,cut,val,det,plus,E,roots=early.setup,early.cut,early.val,early.det,early.plus,early.E,early.roots
from flint import nmod_poly
def red_project(pts,dd,reads,be,hh): # univariate checks in finite residue field quotient
 def q(a):
  p=a if isinstance(a,nmod_poly) else nmod_poly([int(a)%E.pr],E.pr)
  return p%hh
 def rowsel(R):return [(-1)**j*det([[v for k,v in enumerate(r) if k!=j] for r in R])%hh for j in range(4)]
 def interpol(v):
  r=[]
  for i,c in enumerate(pts[:3]):
   z=[w for j,w in enumerate(pts[:3]) if i!=j]
   ww=int((c-z[0])*(c-z[1]))%E.pr;s=pow(ww,-1,E.pr)
   past=[q(z[0]*z[1]),q(-z[0]-z[1]),q(1)]
   r=plus(r,[q(e*v[i]*s) for e in past])
  return (r+[q(0)]*3)[:3]
 gd=[]
 for ids in combinations(range(4),3):
  g=rowsel([reads[i] for i in ids])
  A=[];gg=[]
  for i,m in enumerate(pts[:3]):
   eps=1
   for j,b in enumerate(pts):
    if j!=i:eps=(eps*(m-b))%E.pr
   gg.append(q(eps*g[i]));A.append(q(eps*g[i]*dd[i]))
  rr=interpol([q(A[(i+1)%3]*A[(i+2)%3]) for i in range(3)])
  Qs=[interpol([q(z*w) for z,w in zip(R[:3],gg)]) for R in reads]
  comb=[q(rr[2]*Qs[2][j]+rr[1]*Qs[1][j]+rr[0]*Qs[0][j]) for j in range(3)]
  c,b,a=Qs[3];f,e,d=comb
  gd.append(q((a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)))
 can=hh
 for z in gd:can=can.gcd(z)
 return hh.gcd(be).degree(),can.degree()
def check(ie,ia,kind):
 e,a=roots[ie],roots[ia];mu=[z for k,z in enumerate(roots) if k not in (ie,ia)];pts=[*mu,a]
 t,sig,d2,D,T1,B,Fs,gg,h=setup(a,e,mu,kind)
 for g in gg:h=cut(h,g)
 if h.deg()==0:return print(ie,ia,kind,'already excluded')
 assert h.deg()==h.q.degree()
 reads=[[val(z,E.P(p)).q for p in pts] for z in [*Fs,B]]
 dd=[val(d2,E.P(p)).q for p in mu];rho=val(B,E.P(e)).q
 out=red_project([E.fp(z) for z in pts],dd,reads,rho,h.q)
 assert out==(0,0)
 print(ie,ia,kind,'candidate',h.deg(),'honest/canonical remainder',out,flush=True)
if __name__=='__main__':
 for i,j in ((0,1),(0,2),(0,4),(4,0)):
  for k in ('repeat','double','first','infty'):check(i,j,k)
  from harmonic import check as test_fixed
  test_fixed(i,j)
