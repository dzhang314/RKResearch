module
public import ERK12NativeFourModelAnchoredLift
public import ERK12NativeFixedCompletionJacobi
public import ERK12RealLobattoFiveGrid
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical BigOperators
noncomputable section

/-- The true smallest two real fixed roots have opposite exact
derivative signs. No approximations of the roots are used. -/
theorem real_fixed_lobatto_adjacent_derivative_signs (M : Finset ℝ)
    (five : M.card=5) (model : ∀ x : ℝ,x ∈ M ↔ originalLobattoClockD x=0) :
    ∃ x y : ℝ,x ∈ M ∧ y ∈ M ∧ 0<x ∧ x<1 ∧ 0<y ∧ y<1 ∧
      0<(fixedCompletionD (K:=ℝ)).derivative.eval x ∧
      (fixedCompletionD (K:=ℝ)).derivative.eval y<0 := by
  obtain ⟨z,mono,members,all⟩ := actual_real_lobatto_five_grid
  have cover : M=Finset.univ.image z := by
    ext x
    rw [model,all]
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
  have roots (x : ℝ) (hx : x ∈ M) : fixedCompletionD.eval x=0 :=
    (fixed_completion_D_is_original_root x).2 ((model x).1 hx)
  have prod : fixedCompletionD (K:=ℝ)=
      (X-C (z 0))*(X-C (z 1))*(X-C (z 2))*(X-C (z 3))*(X-C (z 4)) := by
    rw [monic_quintic_eq_full_clock_factors M five _ fixed_completion_D_monic
      fixed_completion_D_degree roots,cover,finiteClockFactors,
      Finset.prod_image (fun i _ j _ eq=>mono.injective eq),Fin.prod_univ_five]
  have at0 : fixedCompletionD.derivative.eval (z 0)=
      (z 0-z 1)*(z 0-z 2)*(z 0-z 3)*(z 0-z 4) := by
    rw [prod]
    simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_one,sub_self,zero_mul,mul_zero,zero_add,
      add_zero,one_mul,mul_one]
  have at1 : fixedCompletionD.derivative.eval (z 1)=
      (z 1-z 0)*(z 1-z 2)*(z 1-z 3)*(z 1-z 4) := by
    rw [prod]
    simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_one,sub_self,zero_mul,mul_zero,zero_add,
      add_zero,one_mul,mul_one]
  refine ⟨z 0,z 1,(model _).2 (members 0).2.2,(model _).2 (members 1).2.2,
    (members 0).1,(members 0).2.1,(members 1).1,(members 1).2.1,?_ ,?_⟩
  · have gap (i : Fin 5) (hi : 0 < i) : z 0-z i<0 := sub_neg.mpr (mono hi)
    rw [at0]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (gap 1 (by decide)) (gap 2 (by decide))) (gap 3 (by decide)))
      (gap 4 (by decide))
  · have gap (i : Fin 5) (hi : 1 < i) : z 1-z i<0 := sub_neg.mpr (mono hi)
    have gap0 : 0<z 1-z 0 := sub_pos.mpr (mono (by decide : (0:Fin 5) < 1))
    rw [at1]
    exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg gap0 (gap 2 (by decide))) (gap 3 (by decide))) (gap 4 (by decide))

#print axioms real_fixed_lobatto_adjacent_derivative_signs
end
end RKResearch.Certified.Graded.ERK12
end
