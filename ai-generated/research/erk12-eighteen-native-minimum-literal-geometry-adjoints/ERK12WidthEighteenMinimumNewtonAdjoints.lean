module
public import ERK12WidthEighteenMinimumProtectedAligned
public import ERK12WidthEighteenNewtonOriginalRows
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→ K}

/-- The original literal b adjoints in the minimum marked reverse
case. They are measured in its actual h band, not in the full
annihilator containing the unit line. -/
theorem actual_minimum_delayed_newton_b_adjoints
    (strict : ∀ i k,i≤ k→ A i k=0) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (P : MinimumProtectedAligned A b t)
    (j : ℕ) (positive : 1≤ j) (paid : j≤ 4) :
    ∃ Q : K[X], Q.degree< (j:WithBot ℕ) ∧
      ((j+1:ℕ):K) • mat A.transpose (reflectedStageWeight A b j)=
        reflectedStageWeight A b (j+1)+weightedEval (reflectedClock A) (quadraticSeed A b) Q ∧
      Q.eval (reflectedClock A penultimate18)=(reflectedClock A penultimate18)^(j-1) := by
  have raw := adjointFlag_credit (A:=A) (b:=b) (monomialCredit A b) (j-1)
    (monomial_mem_credit (A:=A) (b:=b) (j-1) j (by omega))
  have old : reflectedStageRow A b j∈back A b j := by
    change reflectedStageRow A b j∈primitiveBack A b (j-1+1) at raw
    rw [show j-1+1=j by omega,←(D.measured.flagExact j paid).2] at raw
    exact raw
  rw [D.hBand j paid] at old
  obtain ⟨Q,degree,equ⟩ := mem_weightedBand.mp old
  have law : ((j+1:ℕ):K) • mat A.transpose (reflectedStageWeight A b j)=
      reflectedStageWeight A b (j+1)+weightedEval (reflectedClock A) (quadraticSeed A b) Q := by
    have e := congrArg (fun w : Fin 18→ K=>w+reflectedStageWeight A b (j+1)) equ
    rw [reflectedStageRow,sub_add_cancel,add_comm] at e
    exact e.symm
  refine ⟨Q,degree,law,?_⟩
  let x := reflectedClock A penultimate18
  have endWeight : reflectedStageWeight A b j (Fin.last 17)=0 := by
    simp only [reflectedStageWeight,P.terminal,zero_pow (by omega : j≠0),mul_zero]
  have axis := congrFun law penultimate18
  simp only [Pi.smul_apply,smul_eq_mul,mat_transpose_penultimate strict,endWeight,mul_zero,
    Pi.add_apply,weightedEval_apply,P.penH] at axis
  change 0=b penultimate18*x^(j+1)+Q.eval x*(-(b penultimate18*x^2)) at axis
  rw [show j+1=(j-1)+2 by omega,pow_add] at axis
  have result : (b penultimate18*x^2)*(x^(j-1)-Q.eval x)=0 := by
    linear_combination -axis
  exact (sub_eq_zero.mp ((mul_eq_zero.mp result).resolve_left
    (mul_ne_zero P.penLive (pow_ne_zero _ P.penOffUnit)))).symm

/-- The actual hY^k advance in the minimum cut earns the same
degree and literal penultimate root without assuming sharp rank. -/
theorem actual_minimum_delayed_newton_h_adjoints
    (strict : ∀ i k,i≤ k→ A i k=0) {t : Fin 18}
    (D : MinimumAlignedDelayed A b t) (P : MinimumProtectedAligned A b t)
    (k : ℕ) (paid : k≤ 2) :
    ∃ L : K[X], L.degree< ((k+2:ℕ):WithBot ℕ) ∧
      mat A.transpose (reflectedHMark A b k)=weightedEval (reflectedClock A) (quadraticSeed A b) L ∧
      L.eval (reflectedClock A penultimate18)=0 := by
  have v : reflectedHMark A b k∈back A b (k+1) := by
    rw [D.hBand (k+1) (by omega)]
    apply mem_weightedBand.mpr
    refine ⟨X^k,(degree_X_pow_le k).trans_lt (by exact_mod_cast Nat.lt_succ_self k),?_⟩
    funext i
    rw [weightedEval_apply,eval_pow,eval_X,reflectedHMark_at]
  have toNext := adjointFlag_transpose (A:=A) (b:=b) (pairCredit A b) (k+1)
    (Submodule.mem_map_of_mem v)
  change mat A.transpose (reflectedHMark A b k)∈back A b (k+2) at toNext
  rw [D.hBand (k+2) (by omega)] at toNext
  obtain ⟨L,degree,equ⟩ := mem_weightedBand.mp toNext
  refine ⟨L,degree,equ.symm,?_⟩
  have read := congrFun equ penultimate18
  rw [weightedEval_apply,mat_transpose_penultimate strict,reflectedHMark_at,P.terminalH,
    mul_zero,mul_zero] at read
  exact (mul_eq_zero.mp read).resolve_right P.penHLive

#print axioms actual_minimum_delayed_newton_b_adjoints
#print axioms actual_minimum_delayed_newton_h_adjoints

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
