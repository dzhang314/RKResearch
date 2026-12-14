module

public import RKCert.ReviewedNative.GradedProducts
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Genuine paid squares and nonnegative effective donor links.
No stage ordering, distinct clocks, or diagonal assumption is used. -/

namespace RKResearch.Certified.Graded

open RKResearch
open scoped BigOperators Matrix

section Ring
variable {ι R : Type*} [Fintype ι] [CommRing R]
variable {A : Matrix ι ι R} {b : ι → R} {p j k : ℕ}

/-- Grade j costs j+1 at the unmodified output. -/
theorem row_zeroSpace (ho : HasOrder p A b) (pay : j + 1 ≤ p) :
    zeroSpace A j ≤ (row b).ker := by
  simpa only [probe, pow_zero, mul_one] using
    (probe_zeroSpace (j := j) (k := 0) ho (by omega))

/-- Each extra matrix action costs one grade, without any sign assumption. -/
theorem vecMul_pow_zeroSpace [DecidableEq ι]
    (ho : HasOrder p A b) (pay : j + k + 1 ≤ p) :
    zeroSpace A j ≤ (row (b ᵥ* A^k)).ker := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.vecMul_one]
    exact row_zeroSpace ho pay
  | succ k ih =>
    intro v hv
    have h : row (b ᵥ* A^k) (mat A v) = 0 :=
      ih (j := j+1) (by omega) (mat_zeroSpace ho j (by omega) hv)
    rw [row_apply, mat_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← pow_succ] at h
    exact h

end Ring

section

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix ι ι K} {b : ι → K} {p g : ℕ}

private theorem nonnegMass_terms_zero {f : ι → K}
    (hn : ∀ i, 0 ≤ f i) (hz : (∑ i, f i) = 0) (i : ι) : f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (f := f) (s := Finset.univ)
    (fun j _ => hn j)).mp hz i (Finset.mem_univ i)

private theorem weightedFactor_zero_of_square_zero {w x : K}
    (h : w * (x * x) = 0) : w * x = 0 := by
  have h' : (w * x) * x = 0 := by
    simpa only [mul_assoc] using h
  rcases mul_eq_zero.mp h' with hz | hz
  · exact hz
  · rw [hz, mul_zero]

/-- The sign test only needs a silent row. It need not be the output
row of a tableau and may have been filtered by a clock polynomial. -/
theorem defect_weighted_zero_of_silent
    (silent : zeroSpace A (g + g) ≤ (row b).ker)
    (hb : ∀ i, 0 ≤ b i) {v : ι → K} (hv : v ∈ zeroSpace A g) :
    ∀ i, b i * v i = 0 := by
  let f : ι → K := fun i => b i * (v i * v i)
  have hz : (∑ i, f i) = 0 := silent (zeroSpace_mul hv hv)
  have hn (i : ι) : 0 ≤ f i := mul_nonneg (hb i) (mul_self_nonneg (v i))
  intro i
  exact weightedFactor_zero_of_square_zero (nonnegMass_terms_zero hn hz i)

/-- A paid defect square kills the weighted defect at every physical stage. -/
theorem paid_defect_weighted_zero_of_nonneg
    (ho : HasOrder p A b) (pay : g + g + 1 ≤ p)
    (hb : ∀ i, 0 ≤ b i) {v : ι → K} (hv : v ∈ zeroSpace A g) :
    ∀ i, b i * v i = 0 :=
  defect_weighted_zero_of_silent (row_zeroSpace ho pay) hb hv

/-- Nonnegative effective links make the earlier paid A(q²) kill each
    link contribution of q and the literal weighted outgoing column. -/
theorem paid_donor_links_and_outgoing_zero
    (ho : HasOrder p A b) (pay : g + g + 2 ≤ p)
    (links : ∀ i j, 0 ≤ b i * A i j)
    {q : ι → K} (hq : q ∈ zeroSpace A g) :
    (∀ i j, (b i * A i j) * q j = 0) ∧
      (∀ i, b i * mat A q i = 0) := by
  have hsq : q * q ∈ zeroSpace A (g + g) := zeroSpace_mul hq hq
  have adv : mat A (q * q) ∈ zeroSpace A (g + g + 1) :=
    mat_zeroSpace ho (g + g) (by omega) hsq
  let f : ι → ι → K := fun i j => (b i * A i j) * (q j * q j)
  have hz : (∑ i, ∑ j, f i j) = 0 := by
    have h : row b (mat A (q * q)) = 0 := row_zeroSpace ho (by omega) adv
    simpa only [f, row_apply, dotProduct, mat_apply, Matrix.mulVec_apply_eq_sum,
      Pi.mul_apply, Finset.mul_sum, mul_assoc] using h
  have hn (i j : ι) : 0 ≤ f i j := mul_nonneg (links i j) (mul_self_nonneg (q j))
  have rows (i : ι) : (∑ j, f i j) = 0 :=
    nonnegMass_terms_zero (fun u => Finset.sum_nonneg (fun j _ => hn u j)) hz i
  have each (i j : ι) : (b i * A i j) * q j = 0 :=
    weightedFactor_zero_of_square_zero (nonnegMass_terms_zero (hn i) (rows i) j)
  refine ⟨each, ?_⟩
  intro i
  calc
    b i * mat A q i = ∑ j, (b i * A i j) * q j := by
      simp only [mat_apply, Matrix.mulVec_apply_eq_sum, Finset.mul_sum, mul_assoc]
    _ = 0 := Finset.sum_eq_zero (fun j _ => each i j)

/-- Without a sign assumption on the donor links, pay the outgoing square
    one order later. -/
theorem paid_outgoing_weighted_zero_of_nonneg
    (ho : HasOrder p A b) (pay : g + g + 3 ≤ p)
    (hb : ∀ i, 0 ≤ b i) {q : ι → K} (hq : q ∈ zeroSpace A g) :
    ∀ i, b i * mat A q i = 0 := by
  have adv : mat A q ∈ zeroSpace A (g + 1) := mat_zeroSpace ho g (by omega) hq
  exact paid_defect_weighted_zero_of_nonneg ho (by omega) hb adv

end

end RKResearch.Certified.Graded
