from star_regular import *
from star_lost import go as rankcheck
from flint import fmpz_poly
from sympy import sqrt_mod
import os
def pack(p,F,H):
 D,B,C=F.xgcd(H);assert D==1
 rr=[[int(c) for c in f.coeffs()] for f in (F,H,B,C)];f,h,b,c=map(fmpz_poly,rr);A=(f*b+h*c-1).coeffs();assert all(a>=0 and a%p==0 for a in A);rr.append([int(a//p) for a in A]);return rr
def control():
 (ps,G)=run();A,rr=divmod(ps[0],G);B,ss=divmod(ps[1],G);assert not rr and not ss
 for p in (65537,65521):
  cv=lambda q:M([int(z) for z in q.coeffs()],p);A0,B0=cv(A),cv(B);assert (A0.degree(),B0.degree())==(1713,1401);TR[p,'outside','complete']=pack(p,A0,B0)
  rows(p);v=int(sqrt_mod(2,p));rankcheck(p,v);rankcheck(p,-v)
 assert len(TR)==22
def main():
 control()
 s="""module

public import Init

/-! Actual star-gap fifth, genuine quiet eighth. Both regular and rank-lost projective profiles. -/
public section
namespace RKCert.Portable.SDIRK8StarGapWeightIndependentEighth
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
 s+='end RKCert.Portable.SDIRK8StarGapWeightIndependentEighth\nend\n';a=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8StarGapWeightIndependentEighth.lean'
 if os.environ.get('RK8_EMIT')=='1':a.write_text(s)
 else:assert a.read_text()==s
 print('original two genuine gap planes and all remaining physical q fibers; twenty-two public unit gates',len(s),flush=True)
if __name__=='__main__':main()
