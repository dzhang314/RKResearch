from fourth import *
from flint import fmpz_poly
def pack(p,f,h):
 d,a,b=f.xgcd(h);assert d==1
 sto=[[int(c) for c in z.coeffs()] for z in (f,h,a,b)];x,y,a,b=map(fmpz_poly,sto);R=(x*a+y*b-1).coeffs();assert all(i>=0 and i%p==0 for i in R);sto.append([int(x//p) for x in R]);return sto
def main():
 rr={}
 for fr in ('star','arithmetic'):
  ns=exact(fr)[3]
  for p in (65537,65521):
   f,h=[M([int(c)%p for c in n.coeffs()],p) for n in (ns[3],ns[0])]
   assert f.degree()==234 and h.degree()==192 and f.gcd(h)==1
   f=f/f.leading_coefficient();rr[p,fr]=pack(p,f,h)
   print('primitive original absolute gap and true Q/first tap projection, coprime at full true degrees',fr,p,f.degree(),h.degree(),flush=True)
 s="""module

public import Init

/-! Genuine shared physical fourth and genuine silent eighth: complete marked-head terminal Bezout data. -/
public section
namespace RKCert.Portable.SDIRK8MixedQuarticFourthHoleWeightIndependentEighth
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
def radix : Nat := 1 <<< 80
def readBlocks (a : List Nat) : Nat := a.foldr (fun x y => x + (y <<< 2560)) 0
def laneShift (n : Nat) : Nat := (List.replicate (n / 128) ()).foldl (fun a _ => a <<< 10240) (1 <<< (80*(n%128)))
def mask (n bits : Nat) : Nat := ((laneShift n-1)/(radix-1))*((1 <<< bits)-1)
def bounded (n bits x : Nat) : Bool := (x &&& mask n bits) == x
def gate (p : Nat) (f h u v a : Nat) : Bool :=
  decide (p < 2^17 ∧ laneShift 234 ≤ f) &&
  [f,h,u,v].all (bounded 235 17) && bounded 469 32 a &&
  decide (470*(2^17-1)^2<radix ∧ 1+p*(2^32-1)<radix) &&
  f*u+h*v == 1+p*a
"""
 for (p,fr),row in sorted(rr.items()):
  n=fr+('Main' if p==65537 else 'Control')
  for j,cs in zip('fhuva',row):
   bs=17 if j!='a' else 32;assert len(cs)<=(235 if j!='a' else 469) and all(0<=i<2**bs for i in cs)
   blocks=[sum(q<<(80*j) for j,q in enumerate(cs[i:i+32])) for i in range(0,len(cs),32)]
   assert all(((blocks[i//32]>>(80*(i%32)))%(2**80))==q for i,q in enumerate(cs))
   s+='def '+n+j+' : Nat := readBlocks ['+', '.join(map(hex,blocks))+']\n'
  s+='theorem '+n+'MarkedFourth : gate '+str(p)+' '+' '.join(n+j for j in 'fhuva')+' = true := by decide\n'
 s+='end RKCert.Portable.SDIRK8MixedQuarticFourthHoleWeightIndependentEighth\nend\n';path=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8MixedQuarticFourthHoleWeightIndependentEighth.lean'
 if os.environ.get('RK8_EMIT')=='1':path.write_text(s)
 else:assert path.read_text()==s
 print('four absolute original-field gates, both literal signs included through original norms; regenerated public module bytes',len(s),flush=True)
if __name__=='__main__':main()
