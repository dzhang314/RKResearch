module

public import RKWeightXJacobiFive
public import RKTwoEndpointWeightJacobiData

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The exact Jacobi lines with weight X(1-X) -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial NativeMoments
open scoped Classical Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def wxFour (K : Type*) [Field K] : K[X] := ofFn 5 (![(5:K),-60,210,-280,126])

private theorem wx_four_unit_moment (i : Fin 4) :
    (primitive (X^(1+i.val)*wxFour K)).eval 1=0 := by
  rw [wxFour,unit_primitive_ofFn]
  fin_cases i <;> norm_num [Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]

private theorem wx_four_eval_one : (wxFour K).eval 1=1 := by
  rw [wxFour,ofFn_eq_sum_monomial,eval_finsetSum]
  norm_num [eval_monomial,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]

private theorem degree_lower_after_match {P Q : K[X]} {n : ℕ}
    (np : 0<n) (pd : P.natDegree≤n) (qd : Q.natDegree≤n) (top : P.coeff n=Q.coeff n) :
    (P-Q).natDegree≤n-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases e : j=n
  · rw [e,coeff_sub,top,sub_self]
  · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<j),
      coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<j),sub_zero]

private theorem wx_four_line {P : K[X]} (pd : P.natDegree≤4)
    (unit : ∀ k : Fin 4,(primitive (X^(1+k.val)*P)).eval 1=0) :
    ∃ a : K,P=C a*wxFour K := by
  let a : K := P.coeff 4/126
  let Q := C a*wxFour K
  have qd : Q.natDegree≤4 := (natDegree_C_mul_le _ _).trans
    (Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide : 1≤5) _))
  have wxTop : (wxFour K).coeff 4=126 := by
    rw [wxFour,ofFn_coeff_eq_val_of_lt _ (by decide : 4<5)]
    norm_num
  have top : P.coeff 4=Q.coeff 4 := by
    change P.coeff 4=(C a*wxFour K).coeff 4
    rw [coeff_C_mul,wxTop]
    exact (div_mul_cancel₀ _ (by norm_num : (126:K)≠0)).symm
  refine ⟨a,sub_eq_zero.mp (primitive_shifted_marks_detect_at
    (d:=3) (degree_lower_after_match (by decide) pd qd top) (z:=1) one_ne_zero 1 ?_)⟩
  intro k
  simp only [mul_sub,map_sub,eval_sub,unit k,zero_sub,neg_eq_zero]
  have e : X^(1+k.val)*Q=C a*(X^(1+k.val)*wxFour K) := by dsimp [Q]; ring
  rw [e,←smul_eq_C_mul,map_smul,eval_smul,wx_four_unit_moment,smul_zero]

private theorem two_endpoint_low_detector {n : ℕ} {J P : K[X]}
    (pd : P.natDegree≤n-1) (n0 : 0<n) (j1 : J.eval 1=1)
    (line : ∀ Q : K[X], Q.natDegree≤n →
      (∀ k : Fin n,(primitive (X^(1+k.val)*Q)).eval 1=0) → ∃ a : K,Q=C a*J)
    (unit : ∀ k : Fin n,twoEndpointMoment k.val P=0) : P=0 := by
  have factor : (1-(X:K[X])).natDegree≤1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have pd' : ((1-(X:K[X]))*P).natDegree≤n :=
    (natDegree_mul_le_of_le factor pd).trans (by omega)
  obtain ⟨a,eq⟩ := line _ pd' (fun k=>by
    rw [Nat.add_comm,←two_endpoint_moment_apply]
    exact unit k)
  have ev := congrArg (fun Q : K[X]=>Q.eval 1) eq
  simp only [eval_mul,eval_sub,eval_one,eval_X,eval_C,sub_self,zero_mul,j1,mul_one] at ev
  rw [←ev,map_zero,zero_mul] at eq
  have f0 : 1-(X:K[X])≠0 := by
    intro h
    have z := congrArg (fun Q : K[X]=> Q.eval 0) h
    simpa using z
  exact (mul_eq_zero.mp eq).resolve_left f0

private theorem endpoint_line {n : ℕ} {P J : K[X]} {a : K}
    (n0 : 0<n) (pd : P.natDegree≤n) (jd : J.natDegree≤n) (jt : J.coeff n=a) (an : a≠0)
    (kernel : ∀ B : K[X], B.natDegree≤n-1 →
      (∀ k : Fin n,twoEndpointMoment k.val B=0)→ B=0)
    (jm : ∀ k : Fin n,twoEndpointMoment k.val J=0)
    (unit : ∀ k : Fin n,twoEndpointMoment k.val P=0) : ∃ c : K,P=C c*J := by
  let c := P.coeff n/a
  let B := C c*J
  have bd : B.natDegree≤n := (natDegree_C_mul_le _ _).trans jd
  have top : P.coeff n=B.coeff n := by
    change P.coeff n=(C c*J).coeff n
    rw [coeff_C_mul,jt]
    exact (div_mul_cancel₀ _ an).symm
  refine ⟨c,sub_eq_zero.mp (kernel _ (degree_lower_after_match n0 pd bd top) ?_)⟩
  intro k
  change twoEndpointMoment k.val (P-C c*J)=0
  rw [←smul_eq_C_mul,map_sub,map_smul,unit,jm,smul_zero,sub_zero]

theorem four_two_endpoint_moments_jacobi_line {P : K[X]} (pd : P.natDegree≤4)
    (unit : ∀ k : Fin 4,twoEndpointMoment k.val P=0) :
    ∃ c : K,P=C c*twoEndpointJacobiFour K := by
  apply endpoint_line (by decide) pd two_endpoint_jacobi_four_natDegree_le
    two_endpoint_jacobi_four_top_coeff (by norm_num) _ two_endpoint_jacobi_four_moments unit
  intro B bd zero
  exact two_endpoint_low_detector bd (by decide) wx_four_eval_one (fun _=>wx_four_line) zero

theorem five_two_endpoint_moments_jacobi_line {P : K[X]} (pd : P.natDegree≤5)
    (unit : ∀ k : Fin 5,twoEndpointMoment k.val P=0) :
    ∃ c : K,P=C c*twoEndpointJacobiFive K := by
  apply endpoint_line (by decide) pd two_endpoint_jacobi_five_natDegree_le
    two_endpoint_jacobi_five_top_coeff (by norm_num) _ two_endpoint_jacobi_five_moments unit
  intro B bd zero
  have ev : (weightXJacobiFive K).eval 1=1 := by
    rw [weight_x_jacobi_five_eval]
    norm_num
  exact two_endpoint_low_detector bd (by decide) ev (fun _=>degree_five_weight_x_unit_moments_jacobi_line) zero

theorem two_endpoint_jacobi_adjacent_no_common_root {x : K}
    (five : (twoEndpointJacobiFive K).eval x=0) : (twoEndpointJacobiFour K).eval x≠0 := by
  intro four
  have identity :
      (4620*x^4-9240*x^3+6111*x^2-1491*x+100)*(twoEndpointJacobiFour K).eval x+
      (-1470*x^3+2205*x^2-931*x+98)*(twoEndpointJacobiFive K).eval x=2 := by
    rw [two_endpoint_jacobi_four_eval,two_endpoint_jacobi_five_eval]
    ring
  rw [four,five,mul_zero,mul_zero,add_zero] at identity
  norm_num at identity

#print axioms four_two_endpoint_moments_jacobi_line
#print axioms five_two_endpoint_moments_jacobi_line
#print axioms two_endpoint_jacobi_adjacent_no_common_root

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
