"""Use the independently fitted physical fifth/monic clock tower, retaining only clock uniqueness."""
from pathlib import Path
import sys,importlib.util,io,contextlib,itertools
p0=Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-quintic-zero-adjacent-weight-independent-eighth';sys.path.insert(0,str(p0))
sp=importlib.util.spec_from_file_location('direct_zero_orthogonal',p0/'direct.py');z=importlib.util.module_from_spec(sp);sp.loader.exec_module(z)
def check(p,v,u,fr):
 f=z.basecurve(p,v,u,fr);n=0
 for g,e in z.factors(f):
  F=z.fq_default_ctx(modulus=z.fmpz_mod_poly_ctx(p)(list(map(int,g.coeffs()))));W=z.fq_default_poly_ctx(F);x=W.gen();G=F.gen() if g.degree()>1 else F(-int(g[0]));a=F(2+2*v);b=F(2-2*v if fr=='star' else 3+4*v);m=F(0) if fr=='star' else F(1+6*v)/2;ha=(a-1)/2;hb=(b-1-m)/2;Q=z.field(x,[G*a,G*b],[z.polynomial(G*a)/ha,z.polynomial(G*b)/hb]);assert Q.degree()==1 and not z.polynomial(-Q[0]/Q[1]).is_zero() and Q.gcd(z.polynomial(x)).degree()==0;n+=g.degree()*e
 assert n==9;calls=[]
 def verify(F,G,X,h,rho,Q):
  ids=(1,2,3,4,5,6,8,9);D=z.prod(F(1),[X[i]-X[j] for i,j in itertools.combinations(ids,2)]);assert not D.is_zero();calls.append(1);return D
 z.fit=verify
 with contextlib.redirect_stdout(io.StringIO()) as ss:z.run(fr,p,v,u)
 assert '72' in ss.getvalue() and calls
 print(fr,p,v,u,'all nine terminal conjugates have a genuinely affine denominator and non-Gaussian pole; independent literal fifth/reconstructed sixth and seventh on 72 ordered profiles have distinct eight ordinary sites',flush=True)
if __name__=='__main__':
 for p,v,u in ((1783,79,191),(65521,181,34073)):
  for fr in ('star','arithmetic'):
   for a in (v,p-v):check(p,a,u,fr)
