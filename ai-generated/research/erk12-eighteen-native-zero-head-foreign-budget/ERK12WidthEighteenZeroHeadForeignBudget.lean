module
public import ERK12WidthEighteenRawFibreFill
public import ERK12WidthEighteenDelayedModelSpill
public import ERK12WidthEighteenAllRawCensus
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint ERK11BudgetFive
open scoped Matrix BigOperators
noncomputable section

/-- Two distinct sets of numeric labels have disjoint physical
fibres. Count two slots at one set and one at the other without
counting any actual slot twice. -/
theorem finite_two_one_fibre_budget {ι X : Type*} [DecidableEq ι] [DecidableEq X]
    (T : Finset ι) (clock : ι → X) (foreign model : Finset X) (disj : Disjoint foreign model)
    (two : ∀ a∈foreign,2 ≤ (T.filter (fun i=>clock i=a)).card)
    (one : ∀ a∈model,1 ≤ (T.filter (fun i=>clock i=a)).card) :
    2*foreign.card+model.card ≤ T.card := by
  let g := fun a : X => (T.filter (fun i=>clock i=a)).card
  have inImage (a : X) (positive : 0<g a) : a∈T.image clock := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp positive
    obtain ⟨iT,clockI⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_image.mpr ⟨i,iT,clockI⟩
  have covered : foreign∪model⊆T.image clock := by
    intro a h
    rcases Finset.mem_union.mp h with f|m
    · exact inImage a ((by decide : 0<2).trans_le (two a f))
    · exact inImage a ((by decide : 0<1).trans_le (one a m))
  have first : 2*foreign.card ≤ ∑ a∈foreign,g a := by
    calc
      _ = ∑ _a∈foreign,(2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum two
  have second : model.card ≤ ∑ a∈model,g a := by
    calc
      _ = ∑ _a∈model,(1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum one
  calc
    _ ≤ (∑ a∈foreign,g a)+(∑ a∈model,g a) := add_le_add first second
    _ = ∑ a∈foreign∪model,g a := (Finset.sum_union disj).symm
    _ ≤ ∑ a∈T.image clock,g a := Finset.sum_le_sum_of_subset_of_nonneg covered (fun _ _ _=>Nat.zero_le _)
    _ = T.card := (Finset.card_eq_sum_card_image clock T).symm

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

def fixedTerminalClockValue (x : K) : K :=
  x*(132*x^5-330*x^4+300*x^3-120*x^2+20*x-1)

private theorem original_coordinate_off {i j : Fin 18} (ne : i≠j) :
    coordinate (K:=K) j i=0 := by
  classical
  simp [coordinate,ne]

/-- The actual Q=0 delayed profile clears a nonzero constant at
every early nonmodel clock. At a genuinely detected raw head,
the exact local core criterion then charges two real physical rows. -/
theorem actual_all_raw_zero_head_foreign_cost_two
    (strict : ∀ i j,i ≤ j → A i j=0) (allRaw : zeroSpace A 5≤ghostSpace b)
    {cut : Fin 18} (cut0 : cut≠0)
    {w g η : Fin 18 → K} (head : w∈zeroSpace A 5)
    (core : g∈sharpRawAnchoredBalanced A b) (late : LateAt cut.val η) {α : K}
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {a : K} (foreign : fixedTerminalClockValue (1-a)≠0)
    (detected : ¬ ∃ u∈sharpRawAnchoredBalanced A b,
      ∀ i : Fin 18,i < cut → reflectedClock A i=a → u i=w i) :
    ∃ i j : Fin 18,i≠j ∧ i < cut ∧ j < cut ∧ b i=0 ∧ b j=0 ∧
      quadraticSeed A b i≠0 ∧ quadraticSeed A b j≠0 ∧
      reflectedClock A i=a ∧ reflectedClock A j=a := by
  have w0 : w 0=0 := origin_zeroSpace strict 5 head
  apply sharp_raw_nonclearable_constant_cost_two cut0 a foreign (allRaw head) w0 core
    (fun i before _ atA=>?_ ) detected
  have notLast : i≠Fin.last 17 := fun equal=>not_lt_of_ge (Fin.le_last cut) (equal ▸ before)
  have e := congrFun Qzero i
  have terminal : sharpNormalizedTerminal b i=0 := by
    simp only [sharpNormalizedTerminal,Pi.smul_apply,smul_eq_mul,original_coordinate_off notLast,mul_zero]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,terminal,late i before,mul_zero,zero_add,add_zero] at e
  rw [←e,unitSixModel_at]
  change (1:K)-nodes A i=a at atA
  have read : nodes A i=1-a := by linear_combination -atA
  rw [read]
  rfl

variable [CharZero K]

/-- Exact physical count after five observed model openings have
each been shown to use a raw row. The opening hypothesis remains
explicit. At most two distinct nonmodel nonzero clock labels can
carry additional measured head marks. -/
theorem actual_all_raw_zero_head_foreign_at_most_two
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {cut : Fin 18} (cut0 : cut≠0)
    {w g η : Fin 18 → K} (head : w∈zeroSpace A 5)
    (core : g∈sharpRawAnchoredBalanced A b) (late : LateAt cut.val η) {α : K}
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (F M : Finset K) (disj : Disjoint F M) (five : M.card=5)
    (opens : ∀ a∈M,∃ i : Fin 18,i < cut ∧ b i=0 ∧ reflectedClock A i=a)
    (family : ∀ a∈F,fixedTerminalClockValue (1-a)≠0 ∧
      ¬ ∃ u∈sharpRawAnchoredBalanced A b,∀ i : Fin 18,
        i < cut → reflectedClock A i=a → u i=w i) :
    F.card ≤ 2 := by
  classical
  have count := (actual_sharp_all_raw_census strict ho f6 allRaw).1
  have two : ∀ a∈F, 2 ≤ ((physicalZeroSites b).filter (fun i=>reflectedClock A i=a)).card := by
    intro a ha
    obtain ⟨i,j,ne,_,_,bi,bj,_,_,atI,atJ⟩ :=
      actual_all_raw_zero_head_foreign_cost_two strict allRaw cut0 head core late Qzero
        (family a ha).1 (family a ha).2
    exact Finset.one_lt_card.mpr ⟨i,Finset.mem_filter.mpr ⟨mem_physicalZeroSites.mpr bi,atI⟩,
      j,Finset.mem_filter.mpr ⟨mem_physicalZeroSites.mpr bj,atJ⟩,ne⟩
  have one : ∀ a∈M, 1 ≤ ((physicalZeroSites b).filter (fun i=>reflectedClock A i=a)).card := by
    intro a ha
    obtain ⟨i,_,raw,atI⟩ := opens a ha
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨mem_physicalZeroSites.mpr raw,atI⟩⟩
  have ledger := finite_two_one_fibre_budget (physicalZeroSites b) (reflectedClock A) F M disj two one
  omega

#print axioms finite_two_one_fibre_budget
#print axioms actual_all_raw_zero_head_foreign_cost_two
#print axioms actual_all_raw_zero_head_foreign_at_most_two

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
