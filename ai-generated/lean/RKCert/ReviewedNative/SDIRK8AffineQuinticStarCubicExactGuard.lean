module

public import Mathlib.Tactic.Ring

/-! Cleared scalar identities for exact removal of the guard components in
the star/cubic-fifth affine-coprime quintic actual-silent-eighth proof. -/

@[expose] public section
namespace RKCert.ReviewedNative.SDIRK8AffineQuinticStarCubicExactGuard

variable {R : Type*} [CommRing R]

/-- Converse Vieta rule without dividing by a coefficient. In the source
field the exact nonzero leading cubic coefficient and d2 then give the
common quadratic factor with the prescribed sum. -/
theorem cubicFactorOfCleared (a₀ a₁ a₂ a₃ d₁ d₂ y : R) :
    let U := d₂ * a₂ - a₃ * d₁
    let P := d₂ ^ 2 * a₁ - d₁ * U
    a₃ * d₂ ^ 3 * (a₃ * y ^ 3 + a₂ * y ^ 2 + a₁ * y + a₀) -
      (a₃ * d₂ ^ 2 * y ^ 2 + a₃ * d₂ * d₁ * y + P) *
        (a₃ * d₂ * y + U) =
      a₃ * d₂ ^ 3 * a₀ - P * U := by
  dsimp
  ring

/-- A double zero in the signed cofactor when both profile/interpolation
terms vanish once. This is applied in a polynomial ring in the pole. -/
theorem signedDoubleScale (z v c x p f q : R) :
    v * (z * c) * (z * x) * p - (z * f) * (z * q) =
      z ^ 2 * (v * c * x * p - f * q) := by ring

theorem guardedFactor [IsDomain R] (guard value : R)
    (hg : guard ≠ 0) (hv : guard * value = 0) : value = 0 :=
  (mul_eq_zero.mp hv).resolve_left hg

#print axioms cubicFactorOfCleared
#print axioms signedDoubleScale
#print axioms guardedFactor
end RKCert.ReviewedNative.SDIRK8AffineQuinticStarCubicExactGuard
