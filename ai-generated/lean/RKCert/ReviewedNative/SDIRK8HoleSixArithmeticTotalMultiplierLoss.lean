module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8HoleSixArithmeticTotalMultiplierLoss

/-- The two literal sixth multipliers have one common quadrature part.
The combination removes it without dividing by a row or a moment. -/
theorem angularCombination {R : Type*} [CommRing R]
    (U V D mH mE z f₀ f₁ : R)
    (h₀ : f₀=z*U-D*mH) (h₁ : f₁=D*mE+z*V) :
    U*f₁-V*f₀=D*(U*mE+V*mH) := by
  rw [h₀, h₁]
  ring

/-- Only the genuine fourth pad is canceled under total multiplier loss. -/
theorem angularLoss {R : Type*} [CommRing R] [NoZeroDivisors R]
    (U V D mH mE z : R) (hD : D≠0)
    (h₀ : z*U-D*mH=0) (h₁ : D*mE+z*V=0) : U*mE+V*mH=0 := by
  have h : D*(U*mE+V*mH)=0 := by linear_combination U*h₁-V*h₀
  exact (mul_eq_zero.mp h).resolve_left hD

/-- The two conjugate readings in the integral quadratic basis recover
both coordinates after multiplying by their true constant pivots. -/
theorem splitCoordinates {R : Type*} [CommRing R]
    (a b u x y : R) (hx : x=a+u*b) (hy : y=a-u*b) :
    x+y=2*a ∧ x-y=2*u*b := by
  rw [hx, hy]
  constructor <;> ring

end RKCert.ReviewedNative.SDIRK8HoleSixArithmeticTotalMultiplierLoss
