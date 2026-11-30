module

/-! Live polynomial factor removal before specialization. -/@[expose] public section
namespace RKResearch.ERK11Dormant8BasepointExitArithmetic
open Lean.Grind

theorem exactFactorRemoval {R : Type} [CommRing R]
    (g u v : R) (hu : u*g=1) (h : g*v=0) : v=0 := by
  calc
    v = (u*g)*v := by rw [hu]; grind
    _ = u*(g*v) := by grind
    _ = _ := by rw [h]; grind

theorem additionalCoordinateResidues :
    ((17 : Int) % 19) ≠ 0 ∧ ((3 : Int) % 17) ≠ 0 := by decide

end RKResearch.ERK11Dormant8BasepointExitArithmetic
#print axioms RKResearch.ERK11Dormant8BasepointExitArithmetic.exactFactorRemoval
#print axioms RKResearch.ERK11Dormant8BasepointExitArithmetic.additionalCoordinateResidues
