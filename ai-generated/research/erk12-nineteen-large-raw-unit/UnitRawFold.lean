module

public import Init

@[expose] public section

namespace RKResearch.ERK12NineteenUnitRawFold

theorem originalSuffix (width budget start : Nat)
    (hw : width=19) (hb : budget=5) (hs : width-budget≤start) :
    width-start≤5 := by omega

theorem preservedProtected (p r : Nat)
    (hp : p<18) (hr : r<18) :
    max p r≤17 := by omega

theorem livingFold (width raw live : Nat)
    (hw : width=19) (hr : raw=11) (hl : raw+live=width) :
    width-1=18 ∧ live-1=7 := by omega

theorem livingReadRedistribution (bp bt k x y : Int)
    (hk : bt*k=bp) : bp*x+bt*y=bt*(y+k*x) := by
  rw [Int.mul_add, ← Int.mul_assoc, hk]
  omega

theorem rawClockRedistribution (c r k x : Int) :
    c*(r+k*x)=c*r+k*(c*x) := by
  rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm c k, Int.mul_assoc]

#print axioms originalSuffix
#print axioms preservedProtected
#print axioms livingFold
#print axioms livingReadRedistribution
#print axioms rawClockRedistribution

end RKResearch.ERK12NineteenUnitRawFold
