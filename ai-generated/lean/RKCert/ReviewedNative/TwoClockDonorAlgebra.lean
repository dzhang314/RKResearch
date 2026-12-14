module

public import RKCert.ReviewedNative.FilteredDonorBudget
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Finite bivariate masks are paid sums of clock-sandwiched primitives.
The payment is total degree, while the donor law sees one physical slice. -/
namespace RKResearch.Certified.Graded

open RKResearch Polynomial
open scoped Matrix BigOperators

variable {ι R : Type*} [Fintype ι] [CommRing R]
variable {A : Matrix ι ι R} {b : ι → R} {p j q : ℕ}

/-- Entrywise presentation, so no decidable equality on stages is needed. -/
noncomputable def clockSandwich (A : Matrix ι ι R) (u v : ℕ) : Matrix ι ι R :=
  Matrix.of (fun i l => (nodes A i)^u * A i l * (nodes A l)^v)

theorem clockSandwich_eq_diagonal_pow [DecidableEq ι] (A : Matrix ι ι R) (u v : ℕ) :
    clockSandwich A u v =
      (Matrix.diagonal (nodes A))^u * A * (Matrix.diagonal (nodes A))^v := by
  ext i l
  simp only [clockSandwich, Matrix.of_apply, Matrix.diagonal_pow, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.pow_apply]

private theorem mat_clockSandwich (A : Matrix ι ι R) (u v : ℕ) (z : ι → R) :
    mat (clockSandwich A u v) z = (nodes A)^u * mat A ((nodes A)^v*z) := by
  funext i
  simp only [mat_apply, Matrix.mulVec_apply_eq_sum, Pi.mul_apply, Pi.pow_apply,
    clockSandwich, Matrix.of_apply, Finset.mul_sum, mul_assoc]

private theorem clockPower_zeroSpace (A : Matrix ι ι R) (t : ℕ) {z : ι → R}
    (hz : z ∈ zeroSpace A j) : (nodes A)^t*z ∈ zeroSpace A (j+t) := by
  induction t with
  | zero => simpa only [pow_zero, one_mul, Nat.add_zero] using hz
  | succ t ih =>
    have h : nodes A * ((nodes A)^t*z) ∈ zeroSpace A (j+t+1) :=
      diag_zeroSpace A (j+t) ih
    simpa only [pow_succ', mul_assoc, Nat.add_assoc] using h

private theorem clockSandwich_zeroSpace (ho : HasOrder p A b) (u v : ℕ)
    (pay : j+v+1 ≤ p) {z : ι → R} (hz : z ∈ zeroSpace A j) :
    mat (clockSandwich A u v) z ∈ zeroSpace A (j+v+1+u) := by
  have h : mat A ((nodes A)^v*z) ∈ zeroSpace A (j+v+1) :=
    mat_zeroSpace ho (j+v) pay (clockPower_zeroSpace A v hz)
  rw [mat_clockSandwich]
  exact clockPower_zeroSpace A u h

/-- The advance with entry Aᵢⱼ D(cᵢ,cⱼ). Each exponent pair has
one coefficient; unused pairs need not be listed. -/
noncomputable def twoClockAdvance (A : Matrix ι ι R) (s : Finset (ℕ × ℕ))
    (d : ℕ × ℕ → R) : Matrix ι ι R :=
  ∑ ab ∈ s, d ab • clockSandwich A ab.1 ab.2

/-- Physical target polynomial D(cᵢ,X). The existing cycle normalizes
it later by the single composition C(cᵢ) * X. -/
noncomputable def twoClockSlice (A : Matrix ι ι R) (s : Finset (ℕ × ℕ))
    (d : ℕ × ℕ → R) (i : ι) : R[X] :=
  ∑ ab ∈ s, C (d ab * (nodes A i)^ab.1) * X^ab.2

theorem twoClockAdvance_apply (s : Finset (ℕ × ℕ)) (d : ℕ × ℕ → R) (i l : ι) :
    twoClockAdvance A s d i l = A i l * (twoClockSlice A s d i).eval (nodes A l) := by
  simp only [twoClockAdvance, twoClockSlice, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    clockSandwich, Matrix.of_apply, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ab _
  ac_rfl

theorem twoClockSlice_degree_of_target (s : Finset (ℕ × ℕ)) (d : ℕ × ℕ → R)
    (deg : ∀ ab ∈ s, ab.2 ≤ q) (i : ι) :
    (twoClockSlice A s d i).natDegree ≤ q := by
  unfold twoClockSlice
  apply natDegree_sum_le_of_forall_le
  intro ab hab
  exact (natDegree_C_mul_X_pow_le _ _).trans (deg ab hab)

theorem twoClockSlice_degree (s : Finset (ℕ × ℕ)) (d : ℕ × ℕ → R)
    (deg : ∀ ab ∈ s, ab.1+ab.2 ≤ q) (i : ι) :
    (twoClockSlice A s d i).natDegree ≤ q :=
  twoClockSlice_degree_of_target s d (fun ab hab => by have := deg ab hab; omega) i

theorem twoClockAdvance_zeroSpace (ho : HasOrder p A b)
    (s : Finset (ℕ × ℕ)) (d : ℕ × ℕ → R)
    (deg : ∀ ab ∈ s, ab.1+ab.2 ≤ q) (pay : j+q+1 ≤ p) :
    zeroSpace A j ≤ (zeroSpace A (j+q+1)).comap (mat (twoClockAdvance A s d)) := by
  intro z hz
  change ((∑ ab ∈ s, d ab • clockSandwich A ab.1 ab.2) *ᵥ z) ∈ zeroSpace A (j+q+1)
  rw [Matrix.sum_mulVec]
  apply (zeroSpace A (j+q+1)).sum_mem
  intro ab hab
  have total := deg ab hab
  rw [Matrix.smul_mulVec]
  apply (zeroSpace A (j+q+1)).smul_mem
  exact zeroSpace_mono A (by omega)
    (clockSandwich_zeroSpace ho ab.1 ab.2 (by omega) hz)

private def overshootTerms : Finset (ℕ × ℕ) := {(1,0), (0,1)}
private def overshootCoeffs (ab : ℕ × ℕ) : R := if ab = (1,0) then 1 else -1

/-- Literal sign filter for overshooting taps. -/
noncomputable def overshootAdvance (A : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of (fun i l => A i l * (nodes A i-nodes A l))

theorem overshootAdvance_apply (i l : ι) :
    overshootAdvance A i l = A i l * (nodes A i-nodes A l) := rfl

private theorem overshoot_slice (i : ι) :
    twoClockSlice A overshootTerms overshootCoeffs i = C (nodes A i)-X := by
  have h : ((1,0) : ℕ × ℕ) ≠ (0,1) := by decide
  simp only [twoClockSlice, overshootTerms, Finset.sum_pair h, overshootCoeffs,
    ite_true, ite_eq_right h.symm, pow_zero, pow_one, mul_one, one_mul, C_neg, C_1]
  ring

private theorem overshootAdvance_eq (A : Matrix ι ι R) :
    overshootAdvance A = twoClockAdvance A overshootTerms overshootCoeffs := by
  ext i l
  rw [overshootAdvance_apply, twoClockAdvance_apply, overshoot_slice, eval_sub, eval_C, eval_X]

theorem overshootAdvance_zeroSpace (ho : HasOrder p A b) (pay : j+2 ≤ p) :
    zeroSpace A j ≤ (zeroSpace A (j+2)).comap (mat (overshootAdvance A)) := by
  rw [overshootAdvance_eq]
  apply twoClockAdvance_zeroSpace (q := 1) ho overshootTerms overshootCoeffs _ pay
  intro ab hab
  simp only [overshootTerms, Finset.mem_insert, Finset.mem_singleton] at hab
  rcases hab with rfl | rfl <;> decide

end RKResearch.Certified.Graded
