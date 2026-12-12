module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Div
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Triangular exact coefficient read for an affine chart whose
ordinate is multiplied by the inner variable. This avoids checking
zero entries outside the triangle. No tensor or numeric premise
is asserted in this generic lemma. -/
namespace RKResearch.Certified.TriangularPolynomialChart
open Polynomial

variable {R : Type*} [CommRing R]

noncomputable def shifted (P : (R[X])[X]) (c : R) : (R[X])[X] :=
  P.comp (C (C c)+X)

noncomputable def chart (P : (R[X])[X]) (c : R) : (R[X])[X] :=
  P.comp (C (C c)+C (X:R[X])*X)

theorem chart_eq_scaled_shift (P : (R[X])[X]) (c : R) :
    chart P c=(shifted P c).comp (C (X:R[X])*X) := by
  unfold chart shifted
  rw [comp_assoc,add_comp,C_comp,X_comp]

theorem chart_coeff (P : (R[X])[X]) (c : R) (k j : ℕ) :
    ((chart P c).coeff k).coeff j=
      if k≤j then ((shifted P c).coeff k).coeff (j-k) else 0 := by
  rw [chart_eq_scaled_shift,comp_C_mul_X_coeff,coeff_mul_X_pow']

private theorem constant_face_coeff (L : R[X]) (n k j : ℕ) :
    ((C ((X:R[X])^n)*L.map C).coeff k).coeff j=if j=n then L.coeff k else 0 := by
  rw [coeff_C_mul,coeff_map,mul_comm,coeff_C_mul,coeff_X_pow]
  split_ifs <;> simp only [mul_one,mul_zero]

/-- A degree-at-most-n candidate only needs the (n+1)(n+2)/2
coefficients indexed by 0≤k≤j≤n. Each read is in the original
characteristic of the coefficient ring. -/
theorem exact_width_of_triangle (P : (R[X])[X]) (c : R) (L : R[X]) (n : ℕ)
    (degree : L.natDegree≤n)
    (fit : ∀j≤n,∀k≤j,
      ((shifted P c).coeff k).coeff (j-k)=if j=n then L.coeff k else 0) :
    C ((X:R[X])^(n+1))∣chart P c-C ((X:R[X])^n)*L.map C := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro k
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_sub,coeff_sub,chart_coeff,constant_face_coeff]
  by_cases hk : k≤j
  · rw [if_pos hk,fit j (Nat.lt_succ_iff.mp hj) k hk,sub_self]
  · rw [if_neg hk]
    by_cases hn : j=n
    · rw [if_pos hn,coeff_eq_zero_of_natDegree_lt (show L.natDegree<k by omega),sub_zero]
    · rw [if_neg hn,sub_zero]

end RKResearch.Certified.TriangularPolynomialChart
