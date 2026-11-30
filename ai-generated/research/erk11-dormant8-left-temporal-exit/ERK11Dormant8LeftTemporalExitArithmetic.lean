module

/-! Small unit and residue gates for the complete original-left temporal content loss. -/@[expose] public section
namespace RKResearch.ERK11Dormant8LeftTemporalExitArithmetic
open Lean.Grind

theorem calibratedHalfPoolUnit {R : Type} [CommRing R]
    (w F W invw invF invW : R)
    (hw : invw*w=1) (hf : invF*F=1) (hW : invW*W=1) :
    (invw*invF^2*invW)*(w*F^2*W)=1 := by
  calc
    _ = (invw*w)*(invF*F)^2*(invW*W) := by grind
    _ = 1 := by rw [hw,hf,hW]; grind

theorem exactProjectionLedger :
    72+8*156+12*3+12*3+12*8+15*3+48+57*6+138+186+201+282+303+459=(3492:Nat) := by decide

theorem bothOrdinaryDifferences :
    ((14:Int)%29) ≠ 0 ∧ ((8:Int)%29) ≠ 0 := by decide

end RKResearch.ERK11Dormant8LeftTemporalExitArithmetic
#print axioms RKResearch.ERK11Dormant8LeftTemporalExitArithmetic.calibratedHalfPoolUnit
#print axioms RKResearch.ERK11Dormant8LeftTemporalExitArithmetic.exactProjectionLedger
#print axioms RKResearch.ERK11Dormant8LeftTemporalExitArithmetic.bothOrdinaryDifferences
