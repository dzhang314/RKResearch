from quietrank import *
from flint import fmpz_poly
import os
def pack(p,F,H):
 D,B,C=F.xgcd(H);assert D==1
 rr=[[int(c) for c in f.coeffs()] for f in (F,H,B,C)];f,h,b,c=map(fmpz_poly,rr);A=(f*b+h*c-1).coeffs();assert all(a>=0 and a%p==0 for a in A);rr.append([int(a//p) for a in A]);return rr
def main():
 rr=check();TR={(p,("plus" if sg==1 else "minus"),""):pack(p,*pair) for (p,sg),pair in rr.items()}
 s="""module

public import Init

/-! Actual arithmetic forward rank, genuine quiet eighth. No equality of original rear weights. -/
public section
namespace RKCert.Portable.SDIRK8ArithmeticRankWeightIndependentEighth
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
 s+='end RKCert.Portable.SDIRK8ArithmeticRankWeightIndependentEighth\nend\n';a=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8ArithmeticRankWeightIndependentEighth.lean'
 if os.environ.get('RK8_EMIT')=='1':a.write_text(s)
 else:assert a.read_text()==s
 print('four quadratic-inherited genuine-gap unit gates',len(s),flush=True)
if __name__=='__main__':main()
