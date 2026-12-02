module

public import RKCert.ReviewedNative.NativePrimitiveMoments
public import Mathlib.Algebra.Polynomial.OfFn

import Mathlib.Tactic.Ring

@[expose] public section

/-! # A polynomial annihilator gives a coefficient vector in a formal moment kernel -/
namespace RKResearch.Certified.Graded.NativeMoments

open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]

/-- For any list of tested monomial powers, the coefficient vector of a
moment-annihilated polynomial belongs to the kernel of the resulting
scaled moment matrix. The scale may be zero. -/
theorem formal_moment_matrix_kernel {m n : ℕ} (A : Fin m → Fin n → K)
    (power : Fin m → ℕ) (scale : K) {Q D : K[X]}
    (degree : D.natDegree < n)
    (entries : ∀ i j, A i j =
      scale * (primitive (X ^ power i * (Q * X ^ j.val))).eval 1)
    (moments : ∀ i, (primitive (X ^ power i * (Q * D))).eval 1 = 0) :
    ∀ i, ∑ j : Fin n, A i j * D.coeff j.val = 0 := by
  intro i
  have repr : D = ∑ j : Fin n, monomial j.val (D.coeff j.val) := by
    calc
      _ = ofFn n (toFn n D) := (ofFn_comp_toFn_eq_id_of_natDegree_lt degree).symm
      _ = _ := ofFn_eq_sum_monomial _
  have h := moments i
  rw [repr, Finset.mul_sum, Finset.mul_sum, map_sum, eval_finsetSum] at h
  calc
    _ = scale * (∑ j : Fin n,
        (primitive (X ^ power i * (Q * monomial j.val (D.coeff j.val)))).eval 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [entries i j]
      have e : X ^ power i * (Q * monomial j.val (D.coeff j.val)) =
          C (D.coeff j.val) * (X ^ power i * (Q * X ^ j.val)) := by
        rw [← C_mul_X_pow_eq_monomial]
        ring
      rw [e, ← smul_eq_C_mul, map_smul, eval_smul, smul_eq_mul]
      ring
    _ = 0 := by rw [h, mul_zero]

#print axioms formal_moment_matrix_kernel

end RKResearch.Certified.Graded.NativeMoments
