module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8AffineQuinticSilentEightArithmeticJ0

/-- Eliminate the actual shared tail profile parameter. Only the genuine
tail amplitude coefficient is cancelled, not either of the fifth read slopes. -/
theorem affinePoleCross {R : Type*} [CommRing R] [NoZeroDivisors R]
    (C E U₄ U₅ V₄ V₅ : R) (hC : C≠0)
    (h₄ : C*U₄-E*V₄=0) (h₅ : C*U₅-E*V₅=0) :
    V₅*U₄-V₄*U₅=0 := by
  have hr : C*(V₅*U₄-V₄*U₅)=0 := by linear_combination V₅*h₄-V₄*h₅
  exact (mul_eq_zero.mp hr).resolve_left hC

/-- The physical fourth and fifth polynomial necessities have the correct
common profile scale even if the actual fifth affine read loses its slope. -/
theorem fourthFifthScale {R : Type*} [CommRing R]
    (C E Δ q r h₄ S_q J_q F_C F_O y S_y J_y : R) :
    (C*S_q-E*J_q)-C*Δ*(q-r)*h₄ =
      C*(S_q-Δ*(q-r)*h₄)-E*J_q ∧
    F_C*(C*S_y-E*J_y)+F_O*C*Δ*(y-r) =
      C*(F_C*S_y+F_O*Δ*(y-r))-E*(F_C*J_y) := by
  constructor <;> ring

end RKCert.ReviewedNative.SDIRK8AffineQuinticSilentEightArithmeticJ0
