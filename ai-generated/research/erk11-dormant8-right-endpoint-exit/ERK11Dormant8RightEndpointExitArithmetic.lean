module

/-! Scalar specialization and the two actual whole-field ordinary failures. -/@[expose] public section
namespace RKResearch.ERK11Dormant8RightEndpointExitArithmetic
open Lean.Grind

theorem rightOwnAffineZero {R : Type} [CommRing R]
    (w y r₀ r₁ q₀ q₁ : R) (h : q₀=0) :
    (w-y)*r₁*q₀-y*r₀*q₁ = -y*r₀*q₁ := by
  rw [h]
  grind

theorem liveCofactorResidues :
    ((3 : Int) % 61) ≠ 0 ∧ ((26 : Int) % 61) ≠ 0 := by decide

theorem measuredRepresenterResidues :
    ((15 : Int) % 23) ≠ 0 ∧ ((9 : Int) % 23) ≠ 0 := by decide

end RKResearch.ERK11Dormant8RightEndpointExitArithmetic
#print axioms RKResearch.ERK11Dormant8RightEndpointExitArithmetic.rightOwnAffineZero
#print axioms RKResearch.ERK11Dormant8RightEndpointExitArithmetic.liveCofactorResidues
#print axioms RKResearch.ERK11Dormant8RightEndpointExitArithmetic.measuredRepresenterResidues
