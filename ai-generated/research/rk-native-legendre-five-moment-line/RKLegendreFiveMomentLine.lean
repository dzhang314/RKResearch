module

public import RKLegendreSixCubicPrimitiveGate

import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open Polynomial NativeMoments
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def legendreFiveCoeffs : Fin 6 → ℤ := ![-1,30,-210,560,-630,252]

def minimumLegendreFive (K : Type*) [Field K] : K[X] := by
  classical
  exact ofFn 6 (fun i=>(legendreFiveCoeffs i:K))

theorem minimum_legendre_five_natDegree_le : (minimumLegendreFive K).natDegree≤5 := by
  classical
  exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)

theorem minimum_legendre_five_top_coeff : (minimumLegendreFive K).coeff 5=252 := by
  classical
  rw [minimumLegendreFive,ofFn_coeff_eq_val_of_lt _ (by decide : 5<6)]
  norm_num [legendreFiveCoeffs]

theorem minimum_legendre_five_eval (x : K) :
    (minimumLegendreFive K).eval x=252*x^5-630*x^4+560*x^3-210*x^2+30*x-1 := by
  classical
  rw [minimumLegendreFive,ofFn_eq_sum_monomial,eval_finsetSum]
  simp only [eval_monomial,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num [legendreFiveCoeffs]
  ring

theorem minimum_legendre_five_primitive_moment (k : Fin 5) :
    (primitive (X^k.val*minimumLegendreFive K)).eval 1=0 := by
  classical
  rw [minimumLegendreFive,ofFn_eq_sum_monomial,Finset.mul_sum,map_sum,eval_finsetSum]
  have e (j : Fin 6) :
      (primitive (X^k.val*monomial j.val (legendreFiveCoeffs j:K))).eval 1 =
        (legendreFiveCoeffs j:K)/((k.val+j.val+1:ℕ):K) := by
    rw [X_pow_mul_monomial,primitive_monomial,eval_monomial,one_pow,mul_one]
    congr 2
    omega
  simp only [e]
  fin_cases k <;> norm_num [legendreFiveCoeffs,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]

/-- The first five ordinary unit moments single out the degree-five
shifted Legendre line, even when no positivity statement is available. -/
theorem degree_five_unit_moments_legendre_line
    {P : K[X]} (pd : P.natDegree≤5)
    (zero : ∀ k : Fin 5,(primitive (X^k.val*P)).eval 1=0) :
    ∃ a : K,P=C a*minimumLegendreFive K := by
  let a : K := P.coeff 5/252
  let Q := C a*minimumLegendreFive K
  have qd : Q.natDegree≤5 := (natDegree_C_mul_le a _).trans minimum_legendre_five_natDegree_le
  have top : P.coeff 5=Q.coeff 5 := by
    change P.coeff 5=(C a*minimumLegendreFive K).coeff 5
    rw [coeff_C_mul,minimum_legendre_five_top_coeff]
    exact (div_mul_cancel₀ _ (by norm_num : (252:K)≠0)).symm
  have degree : (P-Q).natDegree≤4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n nn
    by_cases e : n=5
    · rw [e,coeff_sub,top,sub_self]
    · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<n),
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<n),sub_zero]
  refine ⟨a,sub_eq_zero.mp (primitive_shifted_marks_detect_at degree (z:=1) one_ne_zero 0 ?_)⟩
  intro k
  simp only [Nat.zero_add,mul_sub,map_sub,eval_sub,zero k,zero_sub,neg_eq_zero]
  have shift : X^k.val*Q=C a*(X^k.val*minimumLegendreFive K) := by dsimp [Q]; ring
  rw [shift,←Polynomial.smul_eq_C_mul,map_smul,eval_smul,minimum_legendre_five_primitive_moment,smul_zero]

/-- Consecutive shifted Legendre polynomials of degrees five and six
do not have a common root over any characteristic-zero field.
This uses the exact recurrence down to the constant polynomial. -/
theorem minimum_legendre_five_ne_zero_at_six_root {x : K}
    (h6 : (minimumLegendreSix K).eval x=0) : (minimumLegendreFive K).eval x≠0 := by
  intro h5
  rw [minimum_legendre_five_eval] at h5
  rw [minimum_legendre_six_eval] at h6
  have h4 : 70*x^4-140*x^3+90*x^2-20*x+1=0 := by
    linear_combination ((11:K)/5)*(2*x-1)*h5-((6:K)/5)*h6
  have h3 : 20*x^3-30*x^2+12*x-1=0 := by
    linear_combination ((9:K)/4)*(2*x-1)*h4-((5:K)/4)*h5
  have h2 : 6*x^2-6*x+1=0 := by
    linear_combination ((7:K)/3)*(2*x-1)*h3-((4:K)/3)*h4
  have h1 : 2*x-1=0 := by
    linear_combination ((5:K)/2)*(2*x-1)*h2-((3:K)/2)*h3
  apply (one_ne_zero : (1:K)≠0)
  linear_combination 3*(2*x-1)*h1-2*h2

#print axioms degree_five_unit_moments_legendre_line
#print axioms minimum_legendre_five_ne_zero_at_six_root

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
