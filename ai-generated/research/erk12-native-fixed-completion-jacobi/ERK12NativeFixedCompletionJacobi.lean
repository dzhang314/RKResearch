module
public import ERK12NativeCardinalPairBezout
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def fixedCompletionLower : K[X] :=
  -(C (5/2)*X^4)+C (25/11)*X^3-C (10/11)*X^2+C (5/33)*X-C (1/132)

def fixedCompletionD : K[X] := X^5+fixedCompletionLower

private theorem fixed_completion_lower_degree :
    (fixedCompletionLower (K:=K)).natDegree ≤ 4 := by
  have d (k : K) (n : ℕ) (h : n ≤ 4) : (C k*X^n).natDegree ≤ 4 := by
    apply (natDegree_C_mul_le _ _).trans
    rwa [natDegree_X_pow]
  have d1 : (C (5/33:K)*X).natDegree ≤ 4 := (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; decide)
  have dc : (C (1/132:K)).natDegree ≤ 4 := by rw [natDegree_C]; decide
  have d2 : (-(C (5/2:K)*X^4)).natDegree ≤ 4 := by rw [natDegree_neg]; exact d _ _ (by decide)
  unfold fixedCompletionLower
  apply (natDegree_sub_le _ _).trans (max_le ?_ dc)
  apply natDegree_add_le_of_degree_le _ d1
  apply (natDegree_sub_le _ _).trans (max_le ?_ (d _ 2 (by decide)))
  exact natDegree_add_le_of_degree_le d2 (d _ 3 (by decide))

theorem fixed_completion_D_monic : (fixedCompletionD (K:=K)).Monic := by
  unfold fixedCompletionD
  have d : (fixedCompletionLower (K:=K)).degree ≤ (4:WithBot ℕ) :=
    (natDegree_le_iff_degree_le).mp (fixed_completion_lower_degree (K:=K))
  exact monic_X_pow_add (n:=5) (d.trans_lt (by decide : (4:WithBot ℕ)<5))

theorem fixed_completion_D_degree : (fixedCompletionD (K:=K)).natDegree=5 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold fixedCompletionD
    have x5 : ((X:K[X])^5).natDegree ≤ 5 := by rw [natDegree_X_pow]
    have l5 : (fixedCompletionLower (K:=K)).natDegree ≤ 5 :=
      (fixed_completion_lower_degree (K:=K)).trans (by decide : 4 ≤ 5)
    exact natDegree_add_le_of_degree_le x5 l5
  · have l : (fixedCompletionLower (K:=K)).coeff 5=0 :=
      coeff_eq_zero_of_natDegree_lt ((fixed_completion_lower_degree (K:=K)).trans_lt (by decide))
    rw [fixedCompletionD,coeff_add,coeff_X_pow_self,l,add_zero]
    exact one_ne_zero

private theorem original_model_scaled (x : K) :
    132*(fixedCompletionD.eval x)=originalLobattoClockD x := by
  simp only [fixedCompletionD,fixedCompletionLower,eval_add,eval_sub,eval_neg,eval_mul,
    eval_pow,eval_X,eval_C,originalLobattoClockD]
  field_simp <;> ring

theorem fixed_completion_D_is_original_root (x : K) :
    fixedCompletionD.eval x=0 ↔ originalLobattoClockD x=0 := by
  rw [←original_model_scaled]
  exact ⟨fun h=>by rw [h,mul_zero],fun h=>(mul_eq_zero.mp h).resolve_left (by norm_num)⟩

private theorem fixed_completion_first_value (x : K) :
    132*(fixedCompletionD.derivative.eval x)=660*x^4-1320*x^3+900*x^2-240*x+20 := by
  simp only [fixedCompletionD,fixedCompletionLower,derivative_add,derivative_sub,derivative_neg,
    derivative_mul,derivative_C,derivative_X_pow,derivative_X,zero_mul,zero_add,
    eval_add,eval_sub,eval_neg,eval_mul,eval_pow,eval_X,eval_C,eval_one]
  norm_num <;> field_simp <;> ring

private theorem fixed_completion_second_value (x : K) :
    132*(fixedCompletionD.derivative.derivative.eval x)=2640*x^3-3960*x^2+1800*x-240 := by
  simp only [fixedCompletionD,fixedCompletionLower,derivative_add,derivative_sub,derivative_neg,
    derivative_mul,derivative_C,derivative_X_pow,derivative_X,derivative_one,zero_mul,zero_add,
    mul_zero,add_zero,derivative_zero,eval_add,eval_sub,eval_neg,eval_mul,eval_pow,eval_X,
    eval_C,eval_one,eval_zero]
  norm_num <;> field_simp <;> ring

/-- Direct checked differential equation on the true fixed
monic polynomial; on a root its last term simply vanishes. -/
theorem fixed_completion_Jacobi_read (x : K) (root : fixedCompletionD.eval x=0) :
    x*(1-x)*fixedCompletionD.derivative.derivative.eval x+
      (2-4*x)*fixedCompletionD.derivative.eval x=0 := by
  have p := original_model_scaled x
  rw [root,mul_zero] at p
  have h := fixed_completion_first_value x
  have g := fixed_completion_second_value x
  apply mul_left_cancel₀ (by norm_num : (132:K) ≠ 0)
  unfold originalLobattoClockD at p
  rw [mul_zero]
  linear_combination x*(1-x)*g+(2-4*x)*h+40*p

/-- A short integral Bézout identity for the actual fixed
quintic and its derivative, no numerical root separation. -/
theorem fixed_completion_D_simple (x : K) (root : fixedCompletionD.eval x=0) :
    fixedCompletionD.derivative.eval x ≠ 0 := by
  intro off
  have p := original_model_scaled x
  rw [root,mul_zero] at p
  unfold originalLobattoClockD at p
  have q := fixed_completion_first_value x
  rw [off,mul_zero] at q
  have h : (10:K)=0 := by
    linear_combination -(-9240*x^3+13860*x^2-6000*x+690)*p-
      (1848*x^4-3696*x^3+2418*x^2-570*x+35)*q
  norm_num at h

#print axioms fixed_completion_D_is_original_root
#print axioms fixed_completion_Jacobi_read
#print axioms fixed_completion_D_simple
end
end RKResearch.Certified.Graded.ERK12.CardinalPair
end
