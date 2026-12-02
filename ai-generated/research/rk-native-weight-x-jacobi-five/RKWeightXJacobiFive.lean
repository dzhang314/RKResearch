module

public import RKFormalPrimitiveMarkKernel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The degree-five shifted Jacobi polynomial for the weight X -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial NativeMoments
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K]

def weightXJacobiFiveCoeffs : Fin 6→ℤ := ![-6,105,-560,1260,-1260,462]

def weightXJacobiFive (K : Type*) [Field K] : K[X] := by
  classical
  exact ofFn 6 (fun i=>(weightXJacobiFiveCoeffs i:K))

theorem weight_x_jacobi_five_natDegree_le : (weightXJacobiFive K).natDegree≤5 := by
  classical
  exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)

theorem weight_x_jacobi_five_top_coeff : (weightXJacobiFive K).coeff 5=462 := by
  classical
  rw [weightXJacobiFive,ofFn_coeff_eq_val_of_lt _ (by decide : 5<6)]
  norm_num [weightXJacobiFiveCoeffs]

theorem weight_x_jacobi_five_eval (x : K) :
    (weightXJacobiFive K).eval x=462*x^5-1260*x^4+1260*x^3-560*x^2+105*x-6 := by
  classical
  rw [weightXJacobiFive,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num [weightXJacobiFiveCoeffs]
  ring

variable [CharZero K]

theorem weight_x_jacobi_five_primitive_moment (k : Fin 5) :
    (primitive (X^(1+k.val)*weightXJacobiFive K)).eval 1=0 := by
  classical
  rw [weightXJacobiFive,ofFn_eq_sum_monomial,Finset.mul_sum,map_sum,eval_finsetSum]
  have e (j : Fin 6) :
      (primitive (X^(1+k.val)*monomial j.val (weightXJacobiFiveCoeffs j:K))).eval 1 =
        (weightXJacobiFiveCoeffs j:K)/((k.val+j.val+2:ℕ):K) := by
    rw [X_pow_mul_monomial,primitive_monomial,eval_monomial,one_pow,mul_one]
    congr 2
    omega
  simp only [e]
  fin_cases k <;> norm_num [weightXJacobiFiveCoeffs,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]

/-- Five formal unit moments with weight X select the shifted
Jacobi line in degrees at most five over any characteristic-zero
field. The lower-degree remainder is detected directly by shifted
Cauchy moments rather than by positivity. -/
theorem degree_five_weight_x_unit_moments_jacobi_line
    {P : K[X]} (pd : P.natDegree≤5)
    (zero : ∀ k : Fin 5,(primitive (X^(1+k.val)*P)).eval 1=0) :
    ∃ a : K,P=C a*weightXJacobiFive K := by
  let a : K := P.coeff 5/462
  let Q := C a*weightXJacobiFive K
  have qd : Q.natDegree≤5 := (natDegree_C_mul_le a _).trans weight_x_jacobi_five_natDegree_le
  have top : P.coeff 5=Q.coeff 5 := by
    change P.coeff 5=(C a*weightXJacobiFive K).coeff 5
    rw [coeff_C_mul,weight_x_jacobi_five_top_coeff]
    exact (div_mul_cancel₀ _ (by norm_num : (462:K)≠0)).symm
  have degree : (P-Q).natDegree≤4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n nn
    by_cases e : n=5
    · rw [e,coeff_sub,top,sub_self]
    · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<n),
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<n),sub_zero]
  refine ⟨a,sub_eq_zero.mp (primitive_shifted_marks_detect_at degree (z:=1) one_ne_zero 1 ?_)⟩
  intro k
  simp only [mul_sub,map_sub,eval_sub,zero k,zero_sub,neg_eq_zero]
  have shift : X^(1+k.val)*Q=C a*(X^(1+k.val)*weightXJacobiFive K) := by dsimp [Q]; ring
  rw [shift,←Polynomial.smul_eq_C_mul,map_smul,eval_smul,weight_x_jacobi_five_primitive_moment,smul_zero]

#print axioms degree_five_weight_x_unit_moments_jacobi_line

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
