module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8HoleSevenArithmeticEarlyRankLoss

/-- Strip a genuinely nonzero anchor, keeping both the simultaneous leading
loss and the regular resultant factor. -/
theorem signedSplit {R : Type*} [CommRing R] [NoZeroDivisors R]
    (S U L Z : R) (hS : S = U*L*Z) (h : S = 0) (hU : U ≠ 0) :
    L = 0 ∨ Z = 0 := by
  have h₀ : U * (L * Z) = 0 := by simpa [hS, mul_assoc] using h
  exact mul_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left hU)

/-- On an exact common leading-loss factor the two padded quadratics are
actual linears. Their linear determinant is necessary even when either
remaining slope vanishes; no division is needed to recover it. -/
theorem linearLoss {R : Type*} [CommRing R]
    (a₀ a₁ a₂ b₀ b₁ b₂ p q L y : R)
    (ha₂ : a₂ = p*L) (hb₂ : b₂ = q*L) (hL : L = 0)
    (ha : a₀ + a₁*y + a₂*y^2 = 0) (hb : b₀ + b₁*y + b₂*y^2 = 0) :
    a₁*b₀ - b₁*a₀ = 0 := by
  simp [ha₂, hL] at ha
  simp [hb₂, hL] at hb
  linear_combination a₁*hb - b₁*ha

end RKCert.ReviewedNative.SDIRK8HoleSevenArithmeticEarlyRankLoss
