module

public import RKPaidReversePrimitiveFlag
public import RKCert.ReviewedNative.GradedProducts

import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! Paid physical transpose ports with no characteristic-zero assumption.
The two summands are annihilator statements before we read their
original coordinate on the quadratic-seed complement. -/

namespace RKResearch.Certified.Graded.Reverse.Thin

open RKResearch Module Polynomial RKCert.Endpoint
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] {s p m : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

/-- The original weighted contrast. This is definitionally the same
formula as the ordered port's reverseContrast; it has no dependency on it. -/
def paidReverseContrast (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K)
    (Q P : K[X]) : Fin s → K :=
  weightedEval (reflectedClock A) b (X * Q) -
    weightedEval (reflectedClock A) (quadraticSeed A b) P

theorem paidReverseContrast_weighted (Q P R : K[X]) :
    weightedEval (reflectedClock A) (paidReverseContrast A b Q P) R =
      weightedEval (reflectedClock A) b (R * (X * Q)) -
        weightedEval (reflectedClock A) (quadraticSeed A b) (R * P) := by
  ext i
  simp only [paidReverseContrast, weightedEval_apply, Pi.sub_apply, eval_mul]
  ring

private theorem reflected_polynomial_in_treeSpace (P : K[X]) :
    (fun i => P.eval (reflectedClock A i)) ∈ treeSpace A P.natDegree := by
  have aff : (1 - (X : K[X])).natDegree = 1 := by
    rw [show (1 - (X : K[X])) = -(X - C (1 : K)) by simp,
      natDegree_neg, natDegree_X_sub_C]
  have eq : (fun i => P.eval (reflectedClock A i)) = evalNodes A (P.comp (1 - X)) := by
    ext i
    simp [reflectedClock, eval_comp]
  rw [eq]
  apply evalNodes_mem_treeSpace A _
  simpa only [aff, mul_one] using
    (natDegree_comp_le : (P.comp (1 - X)).natDegree ≤ P.natDegree * (1 - (X : K[X])).natDegree)

/-- The quadratic seed times a genuine polynomial annihilates E_m
by directly paying the matching rooted product. This avoids relying
on any thin flag or on stage count hypotheses. -/
theorem quadratic_seed_polynomial_annih_paid (ho : HasOrder p A b)
    (P : K[X]) (pay : m + P.natDegree + 3 ≤ p) :
    weightedEval (reflectedClock A) (quadraticSeed A b) P ∈ annih (treeSpace A m) := by
  have d : quadraticSeed A b ∈ primitiveBack A b 1 :=
    adjointFlag_credit (monomialCredit A b) 0 (monomial_mem_credit 0 1 (by decide))
  apply mem_annih.mpr
  intro x hx
  have hprod := treeSpace_mul hx (reflected_polynomial_in_treeSpace (A := A) P)
  have e := mem_annih.mp (primitiveBack_annih ho (m + P.natDegree) 1 (by omega) d) _ hprod
  rw [row_apply, dotProduct] at e ⊢
  convert e using 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply, weightedEval_apply]
  ring

/-- Each of the two actual reflected contrast port residuals lies in
the annihilator of E_m under its own rooted grade budget. -/
theorem reverse_contrast_residuals_paid (ho : HasOrder p A b) (Q P R : K[X])
    (qb : m + Q.natDegree + R.natDegree + 3 ≤ p)
    (pb : m + P.natDegree + R.natDegree + 4 ≤ p) :
    mat A.transpose (weightedEval (reflectedClock A) b (R * (X * Q))) -
      weightedEval (reflectedClock A) b (primitive (R * (X * Q))) ∈
        annih (treeSpace A m) ∧
    mat A.transpose (weightedEval (reflectedClock A) (quadraticSeed A b) (R * P)) ∈
        annih (treeSpace A m) := by
  have dS : (R * (X * Q)).natDegree ≤ R.natDegree + Q.natDegree + 1 := by
    have h := natDegree_mul_le (p := R) (q := X * Q)
    have k := natDegree_mul_le (p := X) (q := Q)
    rw [natDegree_X] at k
    omega
  have dT : (R * P).natDegree ≤ R.natDegree + P.natDegree := natDegree_mul_le
  constructor
  · exact primitiveBack_annih ho m (R.natDegree + Q.natDegree + 1) (by omega)
      (reverse_primitive_flag_paid ho _ (by omega) _ dS)
  · refine mem_annih.mpr ?_
    intro x hx
    rw [row_mat_transpose]
    exact mem_annih.mp (quadratic_seed_polynomial_annih_paid (m := m + 1) ho (R * P) (by omega))
      _ (mat_treeSpace A m hx)

private theorem reverse_port_from_residual_reads (Q P R : K[X]) {i : Fin s}
    (h1 : (mat A.transpose (weightedEval (reflectedClock A) b (R * (X * Q))) -
      weightedEval (reflectedClock A) b (primitive (R * (X * Q)))) i = 0)
    (h2 : mat A.transpose
      (weightedEval (reflectedClock A) (quadraticSeed A b) (R * P)) i = 0) :
    mat A.transpose (weightedEval (reflectedClock A) (paidReverseContrast A b Q P) R) i =
      (primitive (R * (X * Q))).eval (reflectedClock A i) * b i := by
  rw [paidReverseContrast_weighted, map_sub, Pi.sub_apply, h2, sub_zero]
  change mat A.transpose (weightedEval (reflectedClock A) b (R * (X * Q))) i -
    weightedEval (reflectedClock A) b (primitive (R * (X * Q))) i = 0 at h1
  rw [sub_eq_zero.mp h1, weightedEval_apply]

/-- If the entire relevant annihilator is supported on the quadratic
seed, no terminal deletion is necessary for the genuine port read. -/
theorem true_port_eval_paid_full (ho : HasOrder p A b)
    (cover : ∀ w ∈ annih (treeSpace A m), ∀ i, quadraticSeed A b i = 0 → w i = 0)
    (Q P R : K[X])
    (qb : m + Q.natDegree + R.natDegree + 3 ≤ p)
    (pb : m + P.natDegree + R.natDegree + 4 ≤ p)
    {i : Fin s} (off : quadraticSeed A b i = 0) :
    mat A.transpose (weightedEval (reflectedClock A) (paidReverseContrast A b Q P) R) i =
      (primitive (R * (X * Q))).eval (reflectedClock A i) * b i := by
  obtain ⟨r1, r2⟩ := reverse_contrast_residuals_paid ho Q P R qb pb
  exact reverse_port_from_residual_reads Q P R (cover _ r1 i off) (cover _ r2 i off)

private theorem paid_port_transpose_zero_column (t : Fin s) (col : ∀ k, A k t = 0)
    (v : Fin s → K) : mat A.transpose v t = 0 := by
  change (∑ k, A k t * v k) = 0
  exact Finset.sum_eq_zero fun k _ => by rw [col k, zero_mul]

/-- The weaker terminal-deleted cover is enough too: both paid
residuals vanish at the actual zero-reflected-clock zero incoming
transpose row. This has the same scope as the old true port. -/
theorem true_port_eval_paid (ho : HasOrder p A b) {t : Fin s}
    (y0 : reflectedClock A t = 0) (col : ∀ k, A k t = 0)
    (cover : ∀ w ∈ annih (treeSpace A m), w t = 0 →
      ∀ i, quadraticSeed A b i = 0 → w i = 0) (Q P R : K[X])
    (qb : m + Q.natDegree + R.natDegree + 3 ≤ p)
    (pb : m + P.natDegree + R.natDegree + 4 ≤ p)
    {i : Fin s} (off : quadraticSeed A b i = 0) :
    mat A.transpose (weightedEval (reflectedClock A) (paidReverseContrast A b Q P) R) i =
      (primitive (R * (X * Q))).eval (reflectedClock A i) * b i := by
  obtain ⟨r1, r2⟩ := reverse_contrast_residuals_paid ho Q P R qb pb
  have d1 : (mat A.transpose (weightedEval (reflectedClock A) b (R * (X * Q))) -
      weightedEval (reflectedClock A) b (primitive (R * (X * Q)))) t = 0 := by
    rw [Pi.sub_apply, paid_port_transpose_zero_column t col]
    simp [y0, ← coeff_zero_eq_eval_zero]
  have d2 : mat A.transpose
      (weightedEval (reflectedClock A) (quadraticSeed A b) (R * P)) t = 0 :=
    paid_port_transpose_zero_column t col _
  exact reverse_port_from_residual_reads Q P R
    (cover _ r1 d1 i off) (cover _ r2 d2 i off)

end
end RKResearch.Certified.Graded.Reverse.Thin
