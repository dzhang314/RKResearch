"""Independent unit norm for both entire original marked fields; preserves all degrees at both primes."""
from cross import *
from chronology import joint
from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from modular_receipt import assemble,TR
def check(i,p):
 (F,G,H),r,hist=solve(i);assert len(r)==1 and not hist
 f,_v,_=clock0()[i];P0=lambda x:M(x,p);f0=P0([int(z) for z in f.coeffs()]);f0=f0/f0.leading_coefficient();assert f0.degree()==f.degree() and f0.gcd(f0.derivative()).degree()==0
 rec=[]
 for h,e in f0.factor()[1]:
  E=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,h.coeffs()))));C=fq_default_poly_ctx(E);x=E.gen() if h.degree()>1 else E(-int(h[0]));t=C.gen()
  def red0(z):
   d={}
   for (i,j,k,v,w),a in z.to_dict().items():assert not(i or v or w);d[k]=d.get(k,E.zero())+x**j*(int(a.p)*pow(int(a.q),-1,p)%p)
   return C([d.get(i,E.zero()) for i in range(max(d,default=-1)+1)])
  fs=list(map(red0,(F,G,H)));assert [h.degree() for h in fs]==[64,189,69];a,b,c=fs;assert a.gcd(b).gcd(c).degree()==0
  v=joint(E,a,[b,c],p);assert v%p;rec.append((h,v))
 assemble(p,f0,rec,'field'+str(f.degree()),'completeThreeTerminalParents')
