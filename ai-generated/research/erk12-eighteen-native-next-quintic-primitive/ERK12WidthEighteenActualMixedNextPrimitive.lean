module
public import ERK12WidthEighteenActualNextPrimitive
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock RKCert.OneEscape
open ERK11BudgetFive
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Actual strict advance pays one additional original row: if the
input is cleared by any actual quintic pure (not necessarily the invariant core)
at every row before inputStop, its primitive can
be read before outputStop provided outputStop is at most one
physical slot later and the true spill is still zero there. -/
theorem actual_all_raw_prefix_primitive_shadow_of_quintic_one_extra
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {inputStop outputStop : Fin 18} (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18 → K} (late : LateAt outputStop.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (f : K[X]) (degree : f.natDegree≤5)
    {u : Fin 18 → K} (pure : u∈zeroSpace A 5)
    (clear : ∀ i : Fin 18,i < inputStop → u i=f.eval (nodes A i)) :
    ∃ v∈sharpRawAnchoredBalanced A b,∃ P : K[X],P.degree<((r+1:ℕ):WithBot ℕ) ∧
      ∀ i : Fin 18,i < outputStop →
        (primitive f).eval (nodes A i)=v i+P.eval (nodes A i)*w i := by
  let input := evalNodes A f-u
  have paidU : mat A u∈zeroSpace A 6 :=
    mat_zeroSpace_charZero A 5 pure
  have pd := primitive_defect A f degree
  have eq : mat A input-evalNodes A (primitive f)=
      (mat A (evalNodes A f)-evalNodes A (primitive f))-mat A u := by
    dsimp only [input]
    rw [map_sub]
    abel
  have paid : mat A input-evalNodes A (primitive f)∈zeroSpace A 6 := by
    rw [eq]
    exact (zeroSpace A 6).sub_mem pd paidU
  have exit : LateAt outputStop.val (mat A input) := by
    have original : LateAt inputStop.val input := by
      intro i early
      change (evalNodes A f) i-u i=0
      rw [evalNodes_apply,clear i early,sub_self]
    exact (original.mat strict).mono step
  rw [line,actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw,head,
    chain_eq_core_sup_moving,←weightedBand_eq_actual_clock_chain] at paid
  obtain ⟨x,hx,z,hz,rep⟩ := Submodule.mem_sup.mp paid
  obtain ⟨v,hv,t,ht,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨P,dP,rfl⟩ := mem_weightedBand.mp ht
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨-v,(sharpRawAnchoredBalanced A b).neg_mem hv,-P,by rwa [degree_neg],?_⟩
  intro i before
  have e := congrFun rep i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,weightedEval_apply,
    late i before,exit i before,mul_zero,add_zero,zero_sub,evalNodes_apply] at e
  simp only [Pi.neg_apply,eval_neg]
  linear_combination e

#print axioms actual_all_raw_prefix_primitive_shadow_of_quintic_one_extra

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
