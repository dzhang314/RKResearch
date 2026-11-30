"""Two independent residual places and auditable coefficient receipts for the original alternate-star quiet-eighth proof."""
from alt_fiber import *
from modular_receipt import TR,assemble
from flint import nmod_poly,fmpz_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from chronology import joint
import os
def pack(p,F,H):
 D,B,C=F.xgcd(H);assert D==1
 rr=[[int(c) for c in f.coeffs()] for f in (F,H,B,C)];f,h,b,c=map(fmpz_poly,rr);A=(f*b+h*c-1).coeffs();assert all(a>=0 and a%p==0 for a in A);rr.append([int(a//p) for a in A]);return rr
def control():
 fs=run();(P,Q),G=spectra();F,J,H=planes();assert P.degree()==1059 and Q.degree()==882 and G.degree()==411;A,p0=divmod(P,G);B,p1=divmod(Q,G);assert not p0 and not p1
 for p in (65537,65521):
  cv=lambda q:nmod_poly([int(v.p)*pow(int(v.q),-1,p)%p for v in Qq(q).coeffs()],p);A0,B0=cv(A),cv(B);assert A0.degree()==648 and B0.degree()==471;TR[p,'outside','complete']=pack(p,A0,B0)
  for f,w in fs:
   W=cv(f);W=W/W.leading_coefficient();assert W.degree()==f.degree() and W.gcd(W.derivative()).degree()==0;wv=list(map(cv,w));jv,hv=[list(map(cv,qrows(z))) for z in (J,H)];fields=[]
   for fac,e in W.factor()[1]:
    K=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)(list(map(int,fac.coeffs()))));C=fq_default_poly_ctx(K);rd=lambda vs:C([K(list(map(int,(q%fac).coeffs()))) for q in vs]);q=rd(wv);j,h=rd(jv),rd(hv);assert q.degree()==len(w)-1 and q.leading_coefficient()==1 and q.gcd(j).gcd(h).degree()==0
    v=joint(K,q,[j,h],p);assert v%p;fields.append((fac,v))
   assemble(p,W,fields,'fiber'+str(f.degree()),'twoOriginalPlanes')
def main():
 control()
 s="""module

public import Init

/-! Genuine quiet eighth, real coprime alternate-star chart. Rational projector and two exact fiber controls. -/
public section
namespace RKCert.Portable.SDIRK8AlternateStarWeightIndependentEighth
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x+radix*y) 0
def gate (n p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length=n+1 ∧ h.length≤n+1 ∧ u.length≤n+1 ∧ v.length≤n+1 ∧ a.length≤2*n+1) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide ((2*n+4)*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
"""
 for (p,n,_),row in sorted(TR.items()):
  key=n+('Main' if p==65537 else 'Control');d=len(row[0])-1
  for j,a in zip('fhuva',row):s+='def '+key+j+' : List Nat := ['+', '.join(map(str,a))+']\n'
  s+='theorem '+key+'Unit : gate '+str(d)+' '+str(p)+' '+' '.join(key+j for j in 'fhuva')+' = true := by decide\n'
 s+='end RKCert.Portable.SDIRK8AlternateStarWeightIndependentEighth\nend\n';a=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8AlternateStarWeightIndependentEighth.lean'
 if os.environ.get('RK8_EMIT')=='1':a.write_text(s)
 else:assert a.read_text()==s
 print('original two genuine gap planes and all remaining physical q fibers; six public unit gates',len(s),flush=True)
if __name__=='__main__':main()
