module

public import Mathlib.Tactic.Ring

/-! Scalar checks for the exact cubic norm used in the actual
noncubic-star/silent-eighth affine-coprime quintic elimination. -/

@[expose] public section
namespace RKCert.ReviewedNative.SDIRK8AffineQuinticStarCompanionNorm

variable {R : Type*} [CommRing R]

/-- The monic companion uses the homogenized coordinate z = ℓr.
This identity does not require ℓ to be nonzero at any candidate. -/
theorem cubicRescale (a₀ a₁ a₂ ℓ r : R) :
    (ℓ * r) ^ 3 + a₂ * (ℓ * r) ^ 2 +
        a₁ * ℓ * (ℓ * r) + a₀ * ℓ ^ 2 =
      ℓ ^ 2 * (ℓ * r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀) := by ring

/-- One exact multiplication step in the cubic companion quotient, checked
before any three-by-three determinant or arithmetic specialization. -/
theorem companionStep (a₀ a₁ a₂ ℓ z p q w : R)
    (h : z ^ 3 + a₂ * z ^ 2 + a₁ * ℓ * z + a₀ * ℓ ^ 2 = 0) :
    -w * (a₀ * ℓ ^ 2) + (p - w * (a₁ * ℓ)) * z +
        (q - w * a₂) * z ^ 2 =
      z * (p + q * z + w * z ^ 2) := by
  have e :
      (-w * (a₀ * ℓ ^ 2) + (p - w * (a₁ * ℓ)) * z +
          (q - w * a₂) * z ^ 2) - z * (p + q * z + w * z ^ 2) =
        -w * (z ^ 3 + a₂ * z ^ 2 + a₁ * ℓ * z + a₀ * ℓ ^ 2) := by
    ring
  rw [h, mul_zero] at e
  exact sub_eq_zero.mp e

/-- A linear bad-pole center field can be verified by homogeneous evaluation
of the source cubic (the three coefficients need no division in this step). -/
theorem cubicAtClearedLinear (a₀ a₁ a₂ a₃ u v r : R) (h : v * r = -u) :
    v ^ 3 * (a₃ * r ^ 3 + a₂ * r ^ 2 + a₁ * r + a₀) =
        a₃ * (-u) ^ 3 + a₂ * (-u) ^ 2 * v +
          a₁ * (-u) * v ^ 2 + a₀ * v ^ 3 := by
  calc
    _ = a₃ * (v * r) ^ 3 + a₂ * (v * r) ^ 2 * v +
          a₁ * (v * r) * v ^ 2 + a₀ * v ^ 3 := by ring
    _ = _ := by rw [h]

#print axioms cubicRescale
#print axioms companionStep
#print axioms cubicAtClearedLinear
end RKCert.ReviewedNative.SDIRK8AffineQuinticStarCompanionNorm
