module

public import RKCert.ReviewedNative.GradedSeparation
public import RKCert.ReviewedNative.GradedPrimitives

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Consecutive moments of X times a polynomial detect its coefficients
over every field in which the stated original rooted order pays them. -/

namespace RKResearch.Certified.Graded.NativeMoments

open RKResearch Polynomial

noncomputable section

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private theorem primitive_x_moment_coeffs (P : K[X]) {n : ℕ}
    (d : P.natDegree ≤ n) (i : ℕ) :
    (primitive (X ^ i * (X * P))).eval 1 =
      ∑ j : Fin (n + 1), P.coeff j.val / ((i + j.val + 2 : ℕ) : K) := by
  rw [← mul_assoc, ← pow_succ]
  let T : K[X] →ₗ[K] K :=
    (Polynomial.leval 1).comp (primitive.comp (LinearMap.mulLeft K (X ^ (i+1) : K[X])))
  have eq : T P = ∑ j ∈ Finset.range (n+1), P.coeff j / ((i+j+2:ℕ):K) := by
    conv_lhs => rw [P.as_sum_range' (n+1) (by omega), map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (primitive (X^(i+1)*monomial j (P.coeff j))).eval 1 = _
    rw [X_pow_mul_monomial, primitive_monomial, eval_monomial, one_pow, mul_one]
    congr 2
    omega
  rw [← Fin.sum_univ_eq_sum_range] at eq
  exact eq

/-- At degree at most n, the coefficient test needs no integer
denominator above 2n+2. All those casts are paid by the original order. -/
theorem x_moments_detect_paid (ho : HasOrder p A b) {P : K[X]} {n : ℕ}
    (d : P.natDegree ≤ n) (pay : 2*n+2 ≤ p)
    (test : ∀ i : Fin (n+1), (primitive (X^i.val*(X*P))).eval 1=0) : P=0 := by
  have tst (i : Fin (n+1)) :
      (∑ j : Fin (n+1), P.coeff j.val / ((i.val+j.val+2:ℕ):K))=0 :=
    (primitive_x_moment_coeffs P d i.val).symm.trans (test i)
  have z := moments_detect ho (d:=2) (by decide) (by omega)
    (fun i j : Fin (n+1) => by have := i.isLt; have := j.isLt; omega)
    (fun j : Fin (n+1) => P.coeff j.val) tst
  ext j
  rw [coeff_zero]
  by_cases hj : j<n+1
  · exact z ⟨j,hj⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end
end RKResearch.Certified.Graded.NativeMoments
