from hensel import *
from corner import run as corner
from other_fifth import run as finite_other
from flint import fmpz_poly
def data(p,v):
 rs,fs,weights=check(p,v);S=M([0,1],p);u=S**0;h=0*S
 for f,w in ([(f,1) for f in fs]+weights):
  d,b,c=u.xgcd(f);assert d==1 and w%p;h+=u*(((w-h)*b)%f);u*=f
 assert u.degree()==121 and u.gcd(u.derivative())==1
 v0=(h*u.derivative())%u;d,b,c=u.xgcd(v0);assert d==1 and b*u+c*v0==1
 rr=[[int(a) for a in z.coeffs()] for z in (u,v0,b,c)];f,h,b,c=map(fmpz_poly,rr);nn=(f*b+h*c-1).coeffs();assert all(a>=0 and a%p==0 for a in nn);rr.append([int(a//p) for a in nn]);return rr
def main():
 corner();finite_other();go(2,(2,2,1),12);go(3,(3,3,2),4);normalized();R={p:data(p,v) for p,v in [(998244353,116195171),(65537,4080)]}
 s="""module

public import Init

/-! Disjoint source contacts and the complete homogeneous intersection budget for genuine coprime arithmetic quiet-eighth shape. -/
public section
namespace RKCert.Portable.SDIRK8ArithmeticClosedWeightIndependentEighth
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
def radix : Nat := 1 <<< 80
def pack (a : List Nat) : Nat := a.foldr (fun x y => x + radix * y) 0
def gate (p : Nat) (f h u v a : List Nat) : Bool :=
  decide (f.length=122 ∧ h.length≤121 ∧ u.length≤121 ∧ v.length≤121 ∧ a.length≤243) &&
  [f,h,u,v].all (fun z => z.all (fun k => decide (k<p))) &&
  a.all (fun k => decide (1+p*k<radix)) &&
  decide (246*(p-1)^2<radix) &&
  pack f * pack u + pack h * pack v == 1 + p*pack a
"""
 for p,rs in sorted(R.items()):
  n='main' if p==998244353 else 'control'
  for j,ar in zip('fhuva',rs):s+='def '+n+j+' : List Nat := ['+', '.join(map(str,ar))+']\n'
  s+='theorem '+n+'OriginalContactUnit : gate '+str(p)+' '+' '.join(n+j for j in 'fhuva')+' = true := by decide\n'
 s+='theorem exhausted : 2*10 + 2*4*4 + 3*12*2 + 4*6 + 42*4 + 72 = 388 := by decide\nend RKCert.Portable.SDIRK8ArithmeticClosedWeightIndependentEighth\nend\n'
 ff=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8ArithmeticClosedWeightIndependentEighth.lean'
 if os.environ.get('RK8_EMIT')=='1':ff.write_text(s)
 else:assert ff.read_text()==s
 print('all true source-level transverse/contact profiles and local dimensions. Entire original homogeneous common degree is spent:',2*10+2*4*4+3*12*2+4*6+42*4+72,'; compact public gate bytes',len(s),flush=True)
if __name__=='__main__':main()
