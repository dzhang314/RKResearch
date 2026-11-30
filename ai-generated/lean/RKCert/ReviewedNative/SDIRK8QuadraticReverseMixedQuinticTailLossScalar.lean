module

public import Mathlib.Tactic.Ring

/-! Guarded scalar ingredients for the genuine mixed quintic, quadratic
reverse numerator, actual silent-eighth, lost-tail-pivot chart. -/

@[expose] public section
namespace RKCert.ReviewedNative.SDIRK8QuadraticReverseMixedQuinticTailLossScalar

variable {R : Type*} [CommRing R]

/-- The normalized rank-two kernel vector reconstructs both shape
coefficients without dividing by the chosen maximal minor. -/
theorem crossKernel
    (a₀ a₁ a₂ z₀ z₁ z₂ ρ η : R)
    (ha : a₀ + a₁ * ρ + a₂ * η = 0)
    (hz : z₀ + z₁ * ρ + z₂ * η = 0) :
    a₂ * z₀ - a₀ * z₂ = ρ * (a₁ * z₂ - a₂ * z₁) ∧
    a₀ * z₁ - a₁ * z₀ = η * (a₁ * z₂ - a₂ * z₁) := by
  constructor
  · apply sub_eq_zero.mp
    calc
      _ = a₂ * (z₀ + z₁ * ρ + z₂ * η) -
          z₂ * (a₀ + a₁ * ρ + a₂ * η) := by ring
      _ = 0 := by rw [ha, hz]; simp
  · apply sub_eq_zero.mp
    calc
      _ = z₁ * (a₀ + a₁ * ρ + a₂ * η) -
          a₁ * (z₀ + z₁ * ρ + z₂ * η) := by ring
      _ = 0 := by rw [ha, hz]; simp

/-- A genuine original ordinary hole has zero amplitude, so the
signed ordinal polynomial still vanishes when F cannot be divided. -/
theorem signedOrdinal [IsDomain R]
    (f d m v l h r b w μ : R)
    (hd : d = 0) (hb : b ≠ 0) (hw : w ≠ 0)
    (hRead : b * h * w = μ * f)
    (hProduct : m * d = f * (v * m * f * l + h * r)) :
    v * m * f * l + h * r = 0 := by
  by_cases hf : f = 0
  · rw [hf, mul_zero] at hRead
    have hh : h = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hRead).resolve_right hw)).resolve_left hb
    simp [hf, hh]
  · rw [hd, mul_zero] at hProduct
    exact (mul_eq_zero.mp hProduct.symm).resolve_left hf

/-- The actual signed ordinary fifth read scales without a profile
division, hence also at an ordinary shared root. -/
theorem signedFifthScale (h w μ t f Δ η V scale : R)
    (hf : f = Δ * t) (hw : h * w = μ * t)
    (hs : 2800 * μ * scale = V * Δ ^ 2 * η) :
    2800 * (h * (scale * w)) = V * Δ * η * f := by
  calc
    2800 * (h * (scale * w)) = 2800 * scale * (h * w) := by ring
    _ = (2800 * μ * scale) * t := by rw [hw]; ring
    _ = V * Δ * η * f := by rw [hs, hf]; ring

#print axioms crossKernel
#print axioms signedOrdinal
#print axioms signedFifthScale
end RKCert.ReviewedNative.SDIRK8QuadraticReverseMixedQuinticTailLossScalar
