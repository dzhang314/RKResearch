module

/-! Same-clock carrier cancellation and rank-safe half-clock alias arithmetic. -/@[expose] public section
namespace RKResearch.ERK11Dormant8HalfClockAliasesArithmetic
open Lean.Grind

theorem zeroSameClockCarrierContribution {R : Type} [CommRing R]
    (b c f g w : R) (n : Nat) (hb : b+c=0) (hf : f=g) :
    b*w*f^n+c*w*g^n=0 := by
  rw [hf]
  calc
    _ = (b+c)*w*g^n := by grind
    _ = _ := by rw [hb] <;> grind

theorem clearedHalfClock {R : Type} [CommRing R]
    (u d n : R) (h : 2*u=1) (hd : d*u=n) : 2*n-d=0 := by
  calc
    _ = d*(2*u)-d := by rw [← hd] <;> grind
    _ = 0 := by rw [h] <;> grind

theorem exactDegrees :
    156+8*26=(364:Nat) ∧ 408+4*3+4*4+12*7+8*26=(728:Nat) := by decide

theorem fixedPlateauScores :
    ((26*4-11 : Int)%37)=19 ∧ ((26*19-35 : Int)%37)=15 ∧
    ((42*2-37 : Int)%47)=0 ∧ ((42*31-12 : Int)%47)=21 := by decide

theorem middleScores :
    ((45*39-34 : Int)%73)=42 ∧ ((45*47-28 : Int)%73)=43 ∧
    ((21*2-3 : Int)%47)=39 ∧ ((21*16-14 : Int)%47)=40 := by decide

end RKResearch.ERK11Dormant8HalfClockAliasesArithmetic
#print axioms RKResearch.ERK11Dormant8HalfClockAliasesArithmetic.zeroSameClockCarrierContribution
#print axioms RKResearch.ERK11Dormant8HalfClockAliasesArithmetic.clearedHalfClock
#print axioms RKResearch.ERK11Dormant8HalfClockAliasesArithmetic.exactDegrees
#print axioms RKResearch.ERK11Dormant8HalfClockAliasesArithmetic.fixedPlateauScores
#print axioms RKResearch.ERK11Dormant8HalfClockAliasesArithmetic.middleScores
