module

public import Mathlib.Tactic.Ring

/-! Fraction-free scalar equations for the actual distinct fourth/fifth pair
in the affine-quintic strict SDIRK8 reverse-live actual-silent-eighth chart.
The hypotheses identifying literal clocks and shape are source-level. -/

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8AffineQuinticStarCubicPair

variable {R : Type*} [CommRing R]

/-- If the physical pair has sum `l` and product `m`, and the third
cubic root is `w`, this is the signed Vieta equation with no division. -/
theorem cubicPair (a d l m w : R) :
    let a₀ := -a * m * w
    let a₁ := a * (m + l * w)
    let a₂ := -a * (l + w)
    let d₁ := -d * l
    let U := d * a₂ - a * d₁
    let P := d ^ 2 * a₁ - d₁ * U
    P = a * d ^ 2 * m ∧ a₀ * a * d ^ 3 - P * U = 0 := by
  dsimp
  constructor <;> ring

/-- If the ordinary missing quartic contains the same physical quadratic,
both remainder equations vanish after the common scale is cleared. -/
theorem quarticPair (a d l m b₀ b₁ b₂ : R) :
    let d₁ := -d * l
    let m₀ := m * b₀
    let m₁ := m * b₁ - l * b₀
    let m₂ := m * b₂ - l * b₁ + b₀
    let m₃ := b₁ - l * b₂
    let m₄ := b₂
    let Q := d ^ 2 * m₂ - d * d₁ * m₃ + d₁ ^ 2 * m₄
    let J := d * m₃ - 2 * d₁ * m₄
    let P := a * d ^ 2 * m
    a * (d ^ 3 * m₁ - d₁ * Q) - J * P = 0 ∧
      a ^ 2 * d ^ 4 * m₀ - a * Q * P + m₄ * P ^ 2 = 0 := by
  dsimp
  constructor <;> ring

/-- An alternative pivot-free pair transfer is valid even if the leading
cubic coefficient vanishes under reduction. -/
theorem quarticPairAlternate (a d l m w b₀ b₁ b₂ : R) :
    let a₀ := -a * m * w
    let H := -a * d * w
    let d₁ := -d * l
    let m₀ := m * b₀
    let m₁ := m * b₁ - l * b₀
    let m₂ := m * b₂ - l * b₁ + b₀
    let m₃ := b₁ - l * b₂
    let m₄ := b₂
    let Q := d ^ 2 * m₂ - d * d₁ * m₃ + d₁ ^ 2 * m₄
    let J := d * m₃ - 2 * d₁ * m₄
    let L := d ^ 3 * m₁ - d₁ * Q
    H * L - a₀ * d ^ 3 * J = 0 ∧
      H ^ 2 * d ^ 2 * m₀ - d * Q * a₀ * H + d ^ 4 * m₄ * a₀ ^ 2 = 0 ∧
      d ^ 4 * m₀ * J ^ 2 - Q * J * L + m₄ * L ^ 2 = 0 := by
  dsimp
  constructor
  · ring
  · constructor <;> ring

#print axioms cubicPair
#print axioms quarticPair
#print axioms quarticPairAlternate
end RKCert.ReviewedNative.SDIRK8AffineQuinticStarCubicPair
