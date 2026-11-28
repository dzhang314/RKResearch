module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section

namespace RKCert.ReviewedNative.SDIRK8HoleSevenLiteralSixthAffine

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem inherited {P Q : R[X]} {a v : R} (split : P = (X - C a) * Q)
    (hv : v ≠ a) (h : P.eval v = 0) : Q.eval v = 0 := by
  have hz : (v - a) * Q.eval v = 0 := by simpa [split, eval_mul] using h
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hv)

/-- A literal sixth-stage polynomial of degree at most five, padded at its four
physical predecessors, leaves an affine necessary condition at the true sixth
clock. There is no hypothesis on either coefficient of the affine quotient. -/
theorem literalAffine (P : R[X]) (a b s y v : R) (hP : P.natDegree ≤ 5)
    (hba : b ≠ a) (hsa : s ≠ a) (hya : y ≠ a) (hva : v ≠ a)
    (hsb : s ≠ b) (hyb : y ≠ b) (hvb : v ≠ b)
    (hys : y ≠ s) (hvs : v ≠ s) (hvy : v ≠ y)
    (ha : P.eval a = 0) (hb : P.eval b = 0) (hs : P.eval s = 0)
    (hy : P.eval y = 0) (hv : P.eval v = 0) :
    ∃ q₁ q₀ : R,
      P = ((X - C a) * (X - C b) * (X - C s) * (X - C y)) * (C q₁ * X + C q₀) ∧
      q₁ * v + q₀ = 0 := by
  obtain ⟨Pa, hPa⟩ := dvd_iff_isRoot.mpr (show IsRoot P a from ha)
  have hPab := inherited hPa hba hb
  obtain ⟨Pab, hPab'⟩ := dvd_iff_isRoot.mpr (show IsRoot Pa b from hPab)
  have hPabs := inherited hPab' hsb (inherited hPa hsa hs)
  obtain ⟨Pabs, hPabs'⟩ := dvd_iff_isRoot.mpr (show IsRoot Pab s from hPabs)
  have hPabsy := inherited hPabs' hys (inherited hPab' hyb (inherited hPa hya hy))
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot Pabs y from hPabsy)
  have hQv := inherited hQ hvy
    (inherited hPabs' hvs (inherited hPab' hvb (inherited hPa hva hv)))
  let E : R[X] := (X - C a) * (X - C b) * (X - C s) * (X - C y)
  have hE : E.Monic := ((monic_X_sub_C a).mul (monic_X_sub_C b) |>.mul
      (monic_X_sub_C s)).mul (monic_X_sub_C y)
  have hsplit : P = E * Q := by
    rw [hPa, hPab', hPabs', hQ]
    simp only [E, mul_assoc]
  have hd : E.natDegree = 4 := by
    have h₁ := monic_X_sub_C a
    have h₂ := monic_X_sub_C b
    have h₃ := monic_X_sub_C s
    have h₄ := monic_X_sub_C y
    simp only [E, (h₁.mul h₂ |>.mul h₃).natDegree_mul' h₄.ne_zero,
      (h₁.mul h₂).natDegree_mul' h₃.ne_zero, h₁.natDegree_mul' h₂.ne_zero,
      natDegree_X_sub_C]
  have hlin : Q.natDegree ≤ 1 := by
    by_cases hne : Q = 0
    · simp [hne]
    · rw [hsplit, hE.natDegree_mul' hne, hd] at hP
      omega
  refine ⟨Q.coeff 1, Q.coeff 0, ?_, ?_⟩
  · exact hsplit.trans (congrArg (E * ·) (eq_X_add_C_of_natDegree_le_one hlin))
  · rw [eq_X_add_C_of_natDegree_le_one hlin] at hQv
    simpa using hQv

end RKCert.ReviewedNative.SDIRK8HoleSevenLiteralSixthAffine
