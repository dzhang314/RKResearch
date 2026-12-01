from original import solve,lag,lam
from flint import nmod_poly,fmpq_poly
from pathlib import Path
import json,sys,hashlib
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit
name='SDIRK8NineSiteSevenLayerStarCubicStar'
def mod(f,p):return nmod_poly([int(v.p)*pow(int(v.q),-1,p)%p for v in f.coeffs()],p)
def main():
 m0,aux,last=solve();rec={}
 for p in (1009,1129):
  for key,f in [('path',lam(6)),('terminal',last)]:
   a,b=mod(lag,p),mod(f,p);assert a.degree()==7 and b.degree()==f.degree() and a.gcd(b)==1
   rec[key+str(p)]=(p,vec(a,b))
 emit(root/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 T='''module

public import Init

/-! Sparse seven-layer ten-stage obstruction: exact path-mask census, original donor slope factor, and original-field last Euclid unit. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8NineSiteSevenLayerStarCubicStar
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000
def hit (m i : Nat) : Nat := if m.testBit i then 1 else 0
def graphMask (m : Nat) : Bool :=
  let a := hit m 1 + hit m 2
  let b := hit m 3 + hit m 4
  let c := hit m 7 + hit m 8
  let h := hit m 0 + hit m 5 + hit m 6 + hit m 9
  decide (a ≤ 1 → b ≤ 1 → c ≤ 1 →
    (h+a+b+c ≤ 7 ∧ (h+a+b+c=7 → h=4 ∧ a=1 ∧ b=1 ∧ c=1)))
theorem sevenLayerVertexMasks : (List.range 1024).all graphMask = true := by decide
def atC (a : List Int) (i : Nat) : Int := a[i]?.getD 0
def conv (a b : List Int) (i : Nat) : Int :=
  (List.range (i+1)).foldl (fun h j => h + atC a j * atC b (i-j)) 0
def slopeBlock (j : Nat) : Bool :=
  (conv [4,-4] [-2,4,-1] j == conv [-4,4] [2,-4,1] j) &&
  (conv [5,-1] [-2,4,-1] j - atC [-6,18,-9,1] j == conv [-4,4] [1] j)
theorem exactSeventhSlopeFactor : (List.range 4).all slopeBlock = true := by decide
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 256*(p-1)^2 < base) && bounded 128 p f && bounded 128 p h &&
  bounded 128 p u && bounded 128 p v && bounded 256 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,vs) in sorted(rec.items()):
  out=[]
  for j,row in enumerate(vs):
   assert len(row)<=(256 if j==4 else 128) and all(0<=a<2**40 for a in row);out.append(hex(sum(a<<(40*i) for i,a in enumerate(row))))
  T+='theorem '+nm+' : gate '+str(p)+' '+' '.join(out)+' = true := by decide\n';print('exact original diagonal and final pseudo-Euclid unit',nm,hashlib.sha256(repr(vs).encode()).hexdigest())
 emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),T+'end RKCert.Portable.'+name+'\nend\n')
if __name__=='__main__':main()
