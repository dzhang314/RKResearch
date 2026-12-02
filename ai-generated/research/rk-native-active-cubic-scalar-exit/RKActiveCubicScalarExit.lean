module

public import RKActiveCubicHeadArithmetic
public import RKActiveCubicInnerArithmetic
public import RKActiveCubicOuterArithmetic
public import RKActiveCubicTapeSemantics
public import RKFormalMomentMatrixKernel

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # A cubic-quotient obstruction over characteristic-zero fields -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.ActiveCubic

open Polynomial NativeMoments
open RKResearch.Certified.Arithmetic SmallTapeDeterminants
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem top_coefficient_nonzero {P : K[X]} {j : ℕ}
    (n : P ≠ 0) (degree : P.natDegree = j) : P.coeff j ≠ 0 := by
  rw [← degree, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr n

private theorem cubic_normalized_false (x u : K) (xn : x ≠ 0) {D : K[X]}
    (dd : D.natDegree = 3)
    (root : (twoEndedForwardCubic x u).eval x = 0 ∨ D.eval x = 0)
    (h : ∀ k : Fin 5,
      (primitive (X ^ (1 + k.val) * (twoEndedForwardCubic x u * D))).eval 1 = 0) :
    False := by
  have dn : D ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at dd
    omega
  rcases root with hr | hd
  · rw [forward_cubic_eval_at_first_clock] at hr
    have q0 := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero 2 xn)
    have qs : 7*u+2*x = 0 := by
      rw [div_eq_mul_inv] at q0
      exact (mul_eq_zero.mp q0).resolve_right (inv_ne_zero (by norm_num))
    have u0 : u = -(2/7 : K) * x := by
      linear_combination (1/7 : K) * qs
    subst u
    have kernel := formal_moment_matrix_kernel
      (fun i j => IntegerTape.evaluate x (headMatrix i j))
      (fun i => 1 + i.val) (headScale : K)
      (by rw [dd]; decide) (head_matrix_moment x) h
    apply head_minors_cannot_both_vanish (x := x)
    intro i
    exact selected_det_eq_zero kernel (p := (3 : Fin 4))
      (top_coefficient_nonzero dn dd) (headRows i)
  · obtain ⟨E, hE⟩ := dvd_iff_isRoot.mpr (show IsRoot D x from hd)
    have eN : E ≠ 0 := by
      intro ez
      apply dn
      rw [hE, ez, mul_zero]
    have ed : E.natDegree = 2 := by
      rw [hE, natDegree_mul (X_sub_C_ne_zero x) eN, natDegree_X_sub_C] at dd
      omega
    have hE0 (k : Fin 5) :
        (primitive (X ^ (1 + k.val) * ((twoEndedForwardCubic x u * (X - C x)) * E))).eval 1 =
          0 := by
      simpa only [hE, mul_assoc] using h k
    have kernel := formal_moment_matrix_kernel
      (fun i j => IntegerBivariateTape.evaluate x u (dormantMatrix i j))
      (fun i => 1 + i.val) (dormantScale : K)
      (by rw [ed]; decide) (dormant_matrix_moment x u) hE0
    let v : Fin 4 → K := fun j => u ^ j.val
    have coefKernel (i : Fin 5) :
        ∑ j : Fin 4, IntegerTape.evaluate x (coefficientRows i j) * v j = 0 := by
      have dm := selected_det_eq_zero kernel (p := (2 : Fin 3))
        (top_coefficient_nonzero eN ed) (innerRows i)
      exact (inner_evaluation_is_coefficient_sum x u i).symm.trans
        ((inner_det_evaluation x u i).symm.trans dm)
    apply outer_minors_cannot_both_vanish xn
    intro i
    exact selected_det_eq_zero coefKernel (p := (0 : Fin 4))
      (by simp [v]) (headRows i)

omit [CharZero K] in
private theorem eval_primitive_C_mul (c z : K) (Q : K[X]) :
    (primitive (C c * Q)).eval z = c * (primitive Q).eval z := by
  rw [← smul_eq_C_mul, map_smul, eval_smul, smul_eq_mul]

/-- Two forward marks and five genuine unit moments exclude a common
clock root with either degree-three factor. No ordering of the field
or restrictions on the other roots are needed. -/
theorem active_cubic_quotient_false {P D : K[X]} (pd : P.natDegree = 3)
    (pn : P ≠ 0) (dd : D.natDegree = 3) {x : K} (xn : x ≠ 0)
    (root : P.eval x = 0 ∨ D.eval x = 0)
    (marks : ∀ k : Fin 2, (primitive (X ^ (1 + k.val) * P)).eval x = 0)
    (moments : ∀ k : Fin 5, (primitive (X ^ (1 + k.val) * (P * D))).eval 1 = 0) :
    False := by
  let a := P.leadingCoeff⁻¹
  have lc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr pn
  have an : a ≠ 0 := inv_ne_zero lc
  let Q := C a * P
  have qm : Q.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ lc)
  have qd : Q.natDegree = 3 := (natDegree_C_mul an).trans pd
  have qroot : Q.eval x = 0 ∨ D.eval x = 0 :=
    root.imp (fun hz => by simp [Q, hz]) id
  have qmarks (k : Fin 2) : (primitive (X ^ (1 + k.val) * Q)).eval x = 0 := by
    have e : X ^ (1 + k.val) * Q = C a * (X ^ (1 + k.val) * P) := by dsimp [Q]; ring
    rw [e, eval_primitive_C_mul, marks, mul_zero]
  have qmom (k : Fin 5) : (primitive (X ^ (1 + k.val) * (Q * D))).eval 1 = 0 := by
    have e : X ^ (1 + k.val) * (Q * D) = C a * (X ^ (1 + k.val) * (P * D)) := by
      dsimp [Q]
      ring
    rw [e, eval_primitive_C_mul, moments, mul_zero]
  obtain ⟨u, shape⟩ := two_ended_forward_monic_cubic_shape qm qd xn qmarks
  rw [shape] at qroot qmom
  exact cubic_normalized_false x u xn dd qroot qmom

#print axioms active_cubic_quotient_false

end

end RKResearch.Certified.Graded.ERK12.WidthEighteen.ActiveCubic
