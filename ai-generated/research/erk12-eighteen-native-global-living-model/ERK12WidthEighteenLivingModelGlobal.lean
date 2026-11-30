module
public import ERK12WidthEighteenPooledModelEquation
public import ERK12WidthEighteenQZeroRawOpening
public import ERK12WidthEighteenAllRawLateSpill
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair ERK12.ProtectedPools
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The pooled true terminal model confines every original living
clock, including those in the delayed suffix. The result is
independent of any zero-head-numerator condition. -/
theorem actual_all_raw_living_clocks_of_pooled_model
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {g w η : Fin 18 → K} {Q : K[X]} {α : K}
    (core : g∈sharpRawAnchoredBalanced A b) (raw : w∈ghostSpace b)
    (balanced : ∀ a,clockCharge b (reflectedClock A) η a=0)
    (model : unitSixModel A=sharpNormalizedTerminal b+g+weightedEval (nodes A) w Q+α • η) :
    (∀ i,b i≠0 → nodes A i=0 ∨ nodes A i=1 ∨ originalLobattoClockD (nodes A i)=0) ∧
      clockCharge 1 (reflectedClock A) b 0=(1:K)/42 := by
  have pooled := actual_all_raw_pooled_terminal_model strict ho f6 core raw balanced model
  constructor
  · intro i bi
    by_cases unit : nodes A i=1
    · exact Or.inr (Or.inl unit)
    · have mass := actual_all_raw_nonunit_living_clock_mass_nonzero strict ho f6 allRaw bi unit
      let y := reflectedClock A i
      have y0 : y≠0 := by
        intro z
        change (1:K)-nodes A i=0 at z
        exact unit (sub_eq_zero.mp z).symm
      have face := pooled y
      rw [ite_eq_right y0] at face
      have x : (1:K)-y=nodes A i := by
        change (1:K)-(1-nodes A i)=nodes A i
        ring
      rw [x] at face
      have mark := (mul_eq_zero.mp face).resolve_right mass
      exact (mul_eq_zero.mp mark).elim Or.inl (fun h=>Or.inr (Or.inr h))
  · have h := pooled (0:K)
    norm_num [originalLobattoClockD] at h
    exact h

private theorem global_model_axis_vanishes_off {i j : Fin 18} (ne : i≠j) :
    coordinate (K:=K) j i=0 := by
  classical
  simp [coordinate,ne]

/-- When a genuine true living nonunit spill row is used, the
coefficient of its line in the terminal model is exactly zero.
The possible unit-only spill remains a separate alternative. -/
theorem actual_all_raw_nonunit_spill_terminal_coefficient_zero
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {g w η : Fin 18 → K} {Q : K[X]} {α : K}
    (core : g∈sharpRawAnchoredBalanced A b) (raw : w∈ghostSpace b)
    (balanced : ∀ a,clockCharge b (reflectedClock A) η a=0)
    (model : unitSixModel A=sharpNormalizedTerminal b+g+weightedEval (nodes A) w Q+α • η)
    {i : Fin 18} (witness : b i*η i≠0) (nonunit : nodes A i≠1) : α=0 := by
  obtain ⟨live,eη⟩ := mul_ne_zero_iff.mp witness
  have full := (actual_all_raw_living_clocks_of_pooled_model strict ho f6 allRaw
    core raw balanced model).1 i live
  have left : unitSixModel A i=0 := by
    rw [unitSixModel_at]
    change nodes A i*originalLobattoClockD (nodes A i)=0
    exact mul_eq_zero.mpr (full.elim Or.inl (fun h=>Or.inr (h.resolve_left nonunit)))
  have prot := actual_sharp_protected_successors_native strict ho f6
  have ne : i≠Fin.last 17 := fun eq=>nonunit (eq ▸ prot.lastUnit)
  have rz : coordinate (K:=K) (Fin.last 17) i=0 := global_model_axis_vanishes_off ne
  have gg : g i=0 :=
    (mul_eq_zero.mp (mem_ghostSpace.mp (mem_sharpRawAnchoredBalanced.mp core).1.1 i)).resolve_left live
  have ww : w i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left live
  have e := congrFun model i
  simp only [left,sharpNormalizedTerminal,Pi.add_apply,Pi.smul_apply,smul_eq_mul,weightedEval_apply,
    rz,gg,ww,mul_zero,zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_right eη

/-- Native HasOrder ingress: no explicit paid fold, chosen eta,
chosen head, or numerator guard remains in this all-raw clock
constraint. It is not a global stage contradiction. -/
theorem actual_sharp_all_raw_global_living_model
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b) :
    (∀ i,b i≠0 → nodes A i=0 ∨ nodes A i=1 ∨ originalLobattoClockD (nodes A i)=0) ∧
      clockCharge 1 (reflectedClock A) b 0=(1:K)/42 := by
  obtain ⟨_,_,cut,_,_,η,pure,_,visible,pools⟩ :=
    actual_sharp_all_raw_retained_late_spill strict ho f6 allRaw
  obtain ⟨r,w,_,_,_,_,head⟩ := actual_sharp_one_head_over_exact_raw_core strict ho f6
  have no : η ∉ sharpRawSextic A b := fun mem=>visible (Submodule.mem_inf.mp mem).2
  have rank : finrank K (sharpRawSextic A b)=6 := by
    rw [actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw]
    exact (actual_sharp_spill_spread_frame strict ho f6).1
  have cap : sharpRawSextic A b ⊔ K ∙ η ≤ zeroSpace A 6 :=
    sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr pure)
  have line : zeroSpace A 6=sharpRawSextic A b ⊔ K ∙ η := by
    symm
    apply Submodule.eq_of_le_of_finrank_le cap
    rw [Submodule.finrank_sup_span_singleton no,rank]
    exact f6.le
  have w0 := actual_chain_head_mem (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r
  rw [←head,←actual_sharp_all_raw_sextic_eq_spread strict ho f6 allRaw] at w0
  obtain ⟨g,gU,Q,α,_,eq⟩ :=
    actual_all_raw_delayed_terminal_head_relation strict ho f6 allRaw line head
  exact actual_all_raw_living_clocks_of_pooled_model strict ho f6 allRaw gU (Submodule.mem_inf.mp w0).2 pools eq

#print axioms actual_all_raw_living_clocks_of_pooled_model
#print axioms actual_all_raw_nonunit_spill_terminal_coefficient_zero
#print axioms actual_sharp_all_raw_global_living_model

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
