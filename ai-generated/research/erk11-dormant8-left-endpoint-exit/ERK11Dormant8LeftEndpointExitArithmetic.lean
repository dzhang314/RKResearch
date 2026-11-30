module

/-! Scalar endpoint normalization and the exact local field witnesses. -/@[expose] public section
namespace RKResearch.ERK11Dormant8LeftEndpointExitArithmetic
open Lean.Grind

theorem leftOwnAffineZero {R : Type} [CommRing R]
    (a s ℓ₀ ℓ₁ q₀ q₁ : R) (h : q₀=0) :
    (a-s)*ℓ₁*q₀-s*ℓ₀*q₁ = -s*ℓ₀*q₁ := by
  rw [h]
  grind

theorem mismatchMinor :
    ((5*15-25*0 : Int) % 31) = 13 := by decide

theorem ordinaryCofactorFailures :
    ((10 : Int) % 23) ≠ 0 ∧ ((16 : Int) % 23) ≠ 0 := by decide

theorem ordinaryRepresenterFailures :
    ((2 : Int) % 29) ≠ 0 ∧ ((17 : Int) % 29) ≠ 0 := by decide

end RKResearch.ERK11Dormant8LeftEndpointExitArithmetic
#print axioms RKResearch.ERK11Dormant8LeftEndpointExitArithmetic.leftOwnAffineZero
#print axioms RKResearch.ERK11Dormant8LeftEndpointExitArithmetic.mismatchMinor
#print axioms RKResearch.ERK11Dormant8LeftEndpointExitArithmetic.ordinaryCofactorFailures
#print axioms RKResearch.ERK11Dormant8LeftEndpointExitArithmetic.ordinaryRepresenterFailures
