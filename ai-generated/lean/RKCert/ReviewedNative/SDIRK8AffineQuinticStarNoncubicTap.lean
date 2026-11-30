module

public import Mathlib.Tactic.Ring

/-! Fraction-free scalar parts of the true rational star fifth tap in the
affine-coprime quintic actual-silent-eighth chart. -/

@[expose] public section
namespace RKCert.ReviewedNative.SDIRK8AffineQuinticStarNoncubicTap

variable {R : Type*} [CommRing R]

/-- Combine the paid pure-four evaluation with the true fifth tap.
Here z is the actual v_A-h₅, δ its fifth cubic deficit. -/
theorem fifthRead (ds dy e ell s z δ : R)
    (hGraph : 4 * ds * z = e * dy - ell * δ)
    (hTap : 12 * z = 3 * e + 4 * (5 - s) * δ) :
    (3 * ell + 4 * ds * (5 - s)) * δ = 3 * e * (dy - ds) := by
  have h₁ : 12 * ds * z = 3 * (e * dy - ell * δ) := by
    calc
      12 * ds * z = 3 * (4 * ds * z) := by ring
      _ = _ := by rw [hGraph]
  have h₂ : 12 * ds * z = ds * (3 * e + 4 * (5 - s) * δ) := by
    calc
      12 * ds * z = ds * (12 * z) := by ring
      _ = _ := by rw [hTap]
  calc
    (3 * ell + 4 * ds * (5 - s)) * δ =
        3 * e * (dy - ds) +
        (ds * (3 * e + 4 * (5 - s) * δ) - 3 * (e * dy - ell * δ)) := by ring
    _ = _ := by rw [← h₂, ← h₁]; ring

/-- Paid comparison at the actual two nonidentical physical clocks. -/
theorem fifthExceptionalClock (d₁ d₂ s y : R) (hy : 2 * y = 3 * s - 1) :
    2 * (d₁ + d₂ * (s + y)) = 5 * d₂ * s - (d₂ - 2 * d₁) := by
  calc
    2 * (d₁ + d₂ * (s + y)) = 2 * d₁ + d₂ * (2 * s + 2 * y) := by ring
    _ = _ := by rw [hy]; ring

/-- Symbolic secant of the true early-pad cubic, without residue division. -/
theorem cubicSecant (a₀ a₁ a₂ a₃ s y : R) :
    (a₀ + a₁ * y + a₂ * y ^ 2 + a₃ * y ^ 3) -
      (a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3) =
      (y - s) * (a₁ + a₂ * (y + s) + a₃ * (y ^ 2 + y * s + s ^ 2)) := by
  ring

#print axioms fifthRead
#print axioms fifthExceptionalClock
#print axioms cubicSecant
end RKCert.ReviewedNative.SDIRK8AffineQuinticStarNoncubicTap
