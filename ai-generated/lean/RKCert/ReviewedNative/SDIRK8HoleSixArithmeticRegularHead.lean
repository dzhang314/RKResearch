module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8HoleSixArithmeticRegularHead

/-- The true fourth quadratic root makes the fifth profile secant affine. -/
theorem trueFourthSecant {R : Type*} [CommRing R]
    (q₀ q₁ q₂ s y : R) (hs : q₀+q₁*s+q₂*s^2=0) :
    q₀+q₁*y+q₂*y^2=(y-s)*(q₁+q₂*(s+y)) := by
  linear_combination hs

/-- Paired literal fifth and sixth reads cancel the affine secant by the
genuine Cramer determinant only, retaining loss of every other slope. -/
theorem pairedCramerRead {R : Type*} [CommRing R] [NoZeroDivisors R]
    (Δ Q C W A F₀ F₁ F : R) (hΔ : Δ≠0)
    (ha : A=Δ*Q+C*W) (hf : F=Δ*F₀-W*F₁)
    (za : A=0) (zf : F=0) : F₁*Q+C*F₀=0 := by
  have hp : Δ*(F₁*Q+C*F₀)=0 := by
    linear_combination -F₁*ha-C*hf+F₁*za+C*zf
  exact (mul_eq_zero.mp hp).resolve_left hΔ

/-- The paired fifth determinant has the common paid fourth factor. -/
theorem determinantContent {R : Type*} [CommRing R]
    (D a t x₀ x₁ z₀ z₁ w₀ w₁ : R) :
    (D*x₁+a*w₁)*(D*z₀+t*w₀)-(D*x₀+a*w₀)*(D*z₁+t*w₁)=
      D*(D*(x₁*z₀-x₀*z₁)+t*(x₁*w₀-x₀*w₁)+a*(w₁*z₀-w₀*z₁)) := by
  ring

/-- The true fifth cross and literal sixth imply the combined linear
clock equation even when the sixth multiplier drops. -/
theorem sixthCross {R : Type*} [CommRing R] [NoZeroDivisors R]
    (Δ J κ X W F₀ F₁ : R) (hΔ : Δ≠0)
    (h₅ : J*W+κ*Δ*X=0) (h₆ : Δ*F₀-W*F₁=0) : J*F₀+κ*X*F₁=0 := by
  have h : Δ*(J*F₀+κ*X*F₁)=0 := by linear_combination F₁*h₅+J*h₆
  exact (mul_eq_zero.mp h).resolve_left hΔ

/-- The total loss of the combined linear pencil either loses both true
sixth multipliers or forces the same special fourth-clock locus. -/
theorem combinedPencilLoss {R : Type*} [CommRing R] [NoZeroDivisors R]
    (J₀ J₁ κ x F₀ F₁ : R) (hκ : κ≠0)
    (h₀ : J₀*F₀+κ*x*F₁=0) (h₁ : J₁*F₀+κ*F₁=0) :
    (F₀=0 ∧ F₁=0) ∨ J₀=x*J₁ := by
  by_cases h : F₀=0
  · left
    rw [h, mul_zero, zero_add] at h₁
    exact ⟨h,(mul_eq_zero.mp h₁).resolve_left hκ⟩
  · right
    have hp : F₀*(J₀-x*J₁)=0 := by linear_combination h₀-x*h₁
    have hz := (mul_eq_zero.mp hp).resolve_left h
    linear_combination hz

end RKCert.ReviewedNative.SDIRK8HoleSixArithmeticRegularHead
