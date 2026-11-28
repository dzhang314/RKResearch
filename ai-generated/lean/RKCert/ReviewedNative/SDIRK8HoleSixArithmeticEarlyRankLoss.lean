module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8HoleSixArithmeticEarlyRankLoss

/-- The two true clean reads give the rescaled profile at the alternative
anchor, without inverting either individual early column. -/
theorem anchorNumerators {R : Type*} [CommRing R]
    (α β L K D B h : R) (ha : L*α+K*β=h) (hs : D*α+B*β=0) :
    (K*D-L*B)*α=-h*B ∧ (K*D-L*B)*β=h*D := by
  constructor
  · linear_combination K*hs-B*ha
  · linear_combination D*ha-L*hs

/-- The alternate anchor is nonzero from the true literal fourth pad. -/
theorem anchorUnit {R : Type*} [CommRing R] [NoZeroDivisors R]
    (α β L K D B h : R) (ha : L*α+K*β=h) (hs : D*α+B*β=0)
    (hh : h ≠ 0) (hD : D ≠ 0) : K*D-L*B ≠ 0 := by
  intro hu
  have e := (anchorNumerators α β L K D B h ha hs).2
  rw [hu, zero_mul] at e
  exact mul_ne_zero hh hD e.symm

/-- Secant of the actual quadratic and linear profile remainders. -/
theorem secant {R : Type*} [CommRing R] (d₀ d₁ d₂ b₀ b₁ s y : R) :
    (d₀+d₁*s+d₂*s^2)*(b₀+b₁*y)-(b₀+b₁*s)*(d₀+d₁*y+d₂*y^2)=
      (y-s)*(b₁*(d₀+d₁*s+d₂*s^2)-(b₀+b₁*s)*(d₁+d₂*(s+y))) := by
  ring

/-- Combine a true fifth and true sixth read to remove the common
secant value. No nonzero assumption on the sixth slope is used. -/
theorem pairedRead {R : Type*} [CommRing R] [NoZeroDivisors R]
    (U D A V Q C F h f₀ f₁ : R) (hU : U≠0)
    (hA : D*A=U*Q+V*C) (hF : F=U*f₀-h*V*f₁)
    (zA : A=0) (zF : F=0) : h*f₁*Q+C*f₀=0 := by
  have hp : U*(h*f₁*Q+C*f₀)=0 := by
    linear_combination -h*f₁*hA-C*hF+h*f₁*D*zA+C*zF
  exact (mul_eq_zero.mp hp).resolve_left hU

/-- Both sixth coefficients vanish at any genuine loss of its leading
secant multiplier. -/
theorem sixthMultiplierLoss {R : Type*} [CommRing R] [NoZeroDivisors R]
    (U h V f₀ f₁ : R) (hU : U≠0) (h₁ : f₁=0)
    (hF : U*f₀-h*V*f₁=0) : f₀=0 := by
  rw [h₁, mul_zero, sub_zero] at hF
  exact (mul_eq_zero.mp hF).resolve_left hU

/-- Two necessary linear rows annihilate their padded determinant,
even on a simultaneous leading-degree drop. -/
theorem linearProjection {R : Type*} [CommRing R]
    (a b c d y : R) (h₀ : a+b*y=0) (h₁ : c+d*y=0) : b*c-a*d=0 := by
  linear_combination b*h₁-d*h₀

end RKCert.ReviewedNative.SDIRK8HoleSixArithmeticEarlyRankLoss
