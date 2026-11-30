module

/-! Independent scalar guards for the dormant-eight right temporal-content exit. -/@[expose] public section
namespace RKResearch.ERK11Dormant8RightTemporalExitArithmetic
open Lean.Grind

theorem singletonSecondPoolUnit {R : Type} [CommRing R]
    (delta b F iDelta iB iF q : R)
    (hd : iDelta*delta=1) (hb : iB*b=1) (hf : iF*F=1)
    (hq : q=delta*b*F^2) :
    (iDelta*iB*iF^2)*q=1 := by
  rw [hq]
  calc
    _ = (iDelta*delta)*(iB*b)*(iF*F)^2 := by grind
    _ = 1 := by rw [hd,hb,hf]; grind

theorem totalWidthDegree :
    120 + 8*78 + 11*3 + 11*4 + 90 + 186 + 227 + 229 + 297 = (1850 : Nat) := by decide

theorem trueOrdinaryContrasts :
    ((32:Int)%41) ≠ 0 ∧ ((33:Int)%41) ≠ 0 ∧
    ((16:Int)%31) ≠ 0 ∧ ((20:Int)%31) ≠ 0 := by decide

end RKResearch.ERK11Dormant8RightTemporalExitArithmetic
#print axioms RKResearch.ERK11Dormant8RightTemporalExitArithmetic.singletonSecondPoolUnit
#print axioms RKResearch.ERK11Dormant8RightTemporalExitArithmetic.totalWidthDegree
#print axioms RKResearch.ERK11Dormant8RightTemporalExitArithmetic.trueOrdinaryContrasts
