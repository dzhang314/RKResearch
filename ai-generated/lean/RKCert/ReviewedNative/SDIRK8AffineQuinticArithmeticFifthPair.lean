module

public import Mathlib.Tactic.Ring

/-! Fraction-free scalar identities for the two actual arithmetic-front
fifth reads at a reverse-live ordinary-silent eighth. -/

@[expose] public section
namespace RKCert.ReviewedNative.SDIRK8AffineQuinticArithmeticFifthPair

variable {R : Type*} [CommRing R]

/-- The two-column fifth graph determinant has the true fourth pivot as
an exact factor, with no assumption on a chosen fifth coefficient. -/
theorem pairedDeterminant (d ℓ rA rT eA eT pA pT z : R)
    (h : rT * pA - rA * pT = d * z) :
    pA * (d * eT + rT * ℓ) - pT * (d * eA + rA * ℓ) =
      d * (pA * eT - pT * eA + ℓ * z) := by
  calc
    _ = d * (pA * eT - pT * eA) + ℓ * (rT * pA - rA * pT) := by ring
    _ = _ := by rw [h]; ring

/-- The actual fifth rational profile and a paid graph row admit a cubic
after the true earlier pads are cancelled. -/
theorem clearedFifthGraph [IsDomain R] (e2 gap den e p δ hY hS sec : R)
    (h₂ : e2 ≠ 0) (hg : gap ≠ 0)
    (hProfile : den * δ = e2 * hY)
    (hSec : hY - hS = gap * sec)
    (hFourth : hS = 0)
    (hGraph : e2 * gap * p + e * δ = 0) :
    e * sec + den * p = 0 := by
  have he : hY = gap * sec := by simpa [hFourth] using hSec
  have h : (e2 * gap) * (e * sec + den * p) = 0 := by
    calc
      _ = e * (e2 * hY) + den * (e2 * gap * p) := by rw [he]; ring
      _ = den * (e2 * gap * p + e * δ) := by rw [← hProfile]; ring
      _ = 0 := by rw [hGraph, mul_zero]
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero h₂ hg)

/-- The genuinely ordinary fifth condition can use either graph row,
without dividing by either fifth amplitude coefficient. -/
theorem clearedFifthOrdinal [IsDomain R] (e2 gap e p δ RY LY LS sec : R)
    (h₂ : e2 ≠ 0) (hg : gap ≠ 0)
    (hOrd : e2 * LY = δ * RY)
    (hSec : LY - LS = gap * sec)
    (hFourth : LS = 0)
    (hGraph : e2 * gap * p + e * δ = 0) :
    e * sec + p * RY = 0 := by
  have he : LY = gap * sec := by simpa [hFourth] using hSec
  have h : (e2 * gap) * (e * sec + p * RY) = 0 := by
    calc
      _ = e * (e2 * LY) + (e2 * gap * p) * RY := by rw [he]; ring
      _ = (e2 * gap * p + e * δ) * RY := by rw [hOrd]; ring
      _ = 0 := by rw [hGraph, zero_mul]
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero h₂ hg)

#print axioms pairedDeterminant
#print axioms clearedFifthGraph
#print axioms clearedFifthOrdinal
end RKCert.ReviewedNative.SDIRK8AffineQuinticArithmeticFifthPair
