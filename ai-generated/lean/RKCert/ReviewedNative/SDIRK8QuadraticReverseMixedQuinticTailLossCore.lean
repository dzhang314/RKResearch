module

public import Init

/-! Core-only versions of the cleared scalar checks. The explicit
zero-product hypothesis in `signedOrdinal` is satisfied by any domain. -/

@[expose] public section
namespace RKCert.ReviewedNative.SDIRK8QuadraticReverseMixedQuinticTailLossCore

variable {R : Type u} [Lean.Grind.CommRing R]

theorem crossKernel
    (a₀ a₁ a₂ z₀ z₁ z₂ ρ η : R)
    (ha : a₀ + a₁ * ρ + a₂ * η = 0)
    (hz : z₀ + z₁ * ρ + z₂ * η = 0) :
    a₂ * z₀ - a₀ * z₂ = ρ * (a₁ * z₂ - a₂ * z₁) ∧
    a₀ * z₁ - a₁ * z₀ = η * (a₁ * z₂ - a₂ * z₁) := by
  constructor
  · have h : a₂ * (z₀ + z₁ * ρ + z₂ * η) -
        z₂ * (a₀ + a₁ * ρ + a₂ * η) = 0 := by rw [ha, hz]; grind
    grind
  · have h : z₁ * (a₀ + a₁ * ρ + a₂ * η) -
        a₁ * (z₀ + z₁ * ρ + z₂ * η) = 0 := by rw [ha, hz]; grind
    grind

theorem signedOrdinal
    (zeroProduct : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    (f d m v l h r b w μ : R)
    (hd : d = 0) (hb : b ≠ 0) (hw : w ≠ 0)
    (hRead : b * h * w = μ * f)
    (hProduct : m * d = f * (v * m * f * l + h * r)) :
    v * m * f * l + h * r = 0 := by
  by_cases hf : f = 0
  · have h0 : b * h * w = 0 := by grind
    have h1 : b * h = 0 := (zeroProduct (b * h) w h0).resolve_right hw
    have h2 : h = 0 := (zeroProduct b h h1).resolve_left hb
    grind
  · have h0 : f * (v * m * f * l + h * r) = 0 := by grind
    exact (zeroProduct f _ h0).resolve_left hf

theorem signedFifthScale (h w μ t f Δ η V scale : R)
    (hf : f = Δ * t) (hw : h * w = μ * t)
    (hs : 2800 * μ * scale = V * Δ ^ 2 * η) :
    2800 * (h * (scale * w)) = V * Δ * η * f := by
  calc
    2800 * (h * (scale * w)) = 2800 * scale * (h * w) := by grind
    _ = (2800 * μ * scale) * t := by rw [hw]; grind
    _ = V * Δ * η * f := by rw [hs, hf]; grind

#print axioms crossKernel
#print axioms signedOrdinal
#print axioms signedFifthScale
end RKCert.ReviewedNative.SDIRK8QuadraticReverseMixedQuinticTailLossCore
