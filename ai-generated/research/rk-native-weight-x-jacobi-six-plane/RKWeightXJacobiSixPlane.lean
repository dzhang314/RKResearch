module

public import RKWeightXJacobiFive

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The degree-six shifted Jacobi pencil for the weight X -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial NativeMoments

noncomputable section
variable {K : Type*} [Field K]

def weightXJacobiSixCoeffs : Fin 7→ℤ := ![7,-168,1260,-4200,6930,-5544,1716]

def weightXJacobiSix (K : Type*) [Field K] : K[X] := by
  classical
  exact ofFn 7 (fun i=>(weightXJacobiSixCoeffs i:K))

theorem weight_x_jacobi_six_natDegree_le : (weightXJacobiSix K).natDegree≤6 := by
  classical
  exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)

theorem weight_x_jacobi_six_top_coeff : (weightXJacobiSix K).coeff 6=1716 := by
  classical
  rw [weightXJacobiSix,ofFn_coeff_eq_val_of_lt _ (by decide : 6<7)]
  norm_num [weightXJacobiSixCoeffs]

theorem weight_x_jacobi_six_eval (x : K) :
    (weightXJacobiSix K).eval x=1716*x^6-5544*x^5+6930*x^4-4200*x^3+1260*x^2-168*x+7 := by
  classical
  rw [weightXJacobiSix,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num [weightXJacobiSixCoeffs]
  ring

variable [CharZero K]

theorem weight_x_jacobi_six_primitive_moment (k : Fin 5) :
    (primitive (X^(1+k.val)*weightXJacobiSix K)).eval 1=0 := by
  classical
  rw [weightXJacobiSix,ofFn_eq_sum_monomial,Finset.mul_sum,map_sum,eval_finsetSum]
  have e (j : Fin 7) :
      (primitive (X^(1+k.val)*monomial j.val (weightXJacobiSixCoeffs j:K))).eval 1 =
        (weightXJacobiSixCoeffs j:K)/((k.val+j.val+2:ℕ):K) := by
    rw [X_pow_mul_monomial,primitive_monomial,eval_monomial,one_pow,mul_one]
    congr 2
    omega
  simp only [e]
  fin_cases k <;> norm_num [weightXJacobiSixCoeffs,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]

/-- Five consecutive unit moments for the weight X cut out the
degree-five/six Jacobi plane in degrees at most six over
characteristic-zero fields. No root or sign assumption is needed. -/
theorem degree_six_weight_x_unit_moments_jacobi_plane {P : K[X]}
    (pd : P.natDegree≤6) (zero : ∀ k : Fin 5,(primitive (X^(1+k.val)*P)).eval 1=0) :
    ∃ a b : K,P=C a*weightXJacobiSix K+C b*weightXJacobiFive K := by
  let a : K := P.coeff 6/1716
  let Q := C a*weightXJacobiSix K
  have qd : Q.natDegree≤6 := (natDegree_C_mul_le a _).trans weight_x_jacobi_six_natDegree_le
  have top : P.coeff 6=Q.coeff 6 := by
    change P.coeff 6=(C a*weightXJacobiSix K).coeff 6
    rw [coeff_C_mul,weight_x_jacobi_six_top_coeff]
    exact (div_mul_cancel₀ _ (by norm_num : (1716:K)≠0)).symm
  have degree : (P-Q).natDegree≤5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n nn
    by_cases e : n=6
    · rw [e,coeff_sub,top,sub_self]
    · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<n),
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<n),sub_zero]
  have rem (k : Fin 5) : (primitive (X^(1+k.val)*(P-Q))).eval 1=0 := by
    simp only [mul_sub,map_sub,eval_sub,zero k,zero_sub,neg_eq_zero]
    have shift : X^(1+k.val)*Q=C a*(X^(1+k.val)*weightXJacobiSix K) := by dsimp [Q]; ring
    rw [shift,←Polynomial.smul_eq_C_mul,map_smul,eval_smul,weight_x_jacobi_six_primitive_moment,smul_zero]
  obtain ⟨b,eq⟩ := degree_five_weight_x_unit_moments_jacobi_line degree rem
  exact ⟨a,b,by rw [←eq]; dsimp only [Q]; ring⟩

/-- The two successive weight-X Jacobi polynomials have no
common evaluation root. This exact integer relation is checked
without real root estimates or a determinant. -/
theorem weight_x_jacobi_five_six_no_common_root {x : K}
    (five : (weightXJacobiFive K).eval x=0)
    (six : (weightXJacobiSix K).eval x=0) : False := by
  have identity :
      (180180*x^5-462000*x^4+429660*x^3-174888*x^2+29337*x-1440)*
        (weightXJacobiFive K).eval x+
      (-48510*x^4+99960*x^3-68355*x^2+17346*x-1225)*
        (weightXJacobiSix K).eval x = (65:K) := by
    rw [weight_x_jacobi_five_eval,weight_x_jacobi_six_eval]
    ring
  rw [five,six,mul_zero,mul_zero,add_zero] at identity
  exact (by norm_num : (65:K)≠0) identity.symm

#print axioms weight_x_jacobi_six_primitive_moment
#print axioms degree_six_weight_x_unit_moments_jacobi_plane
#print axioms weight_x_jacobi_five_six_no_common_root

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
