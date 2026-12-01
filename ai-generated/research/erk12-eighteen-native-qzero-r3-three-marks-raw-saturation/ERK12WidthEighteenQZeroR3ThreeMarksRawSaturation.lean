module
public import ERK12WidthEighteenQZeroMeasuredEventBudget
public import ERK12WidthEighteenZeroHeadForeignBudget
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Three total nonmodel head marks saturate all ten literal
zero-weight rows: two nonzero foreign fibres cost two each and
the numerical-zero mark plus five model openings cost one each.
Every raw row is already measured, so no original row is omitted
and the genuine retained cut is exactly 12. -/
theorem actual_qzero_rank_three_three_total_marks_raw_saturated
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i<cut → i ∈ Ret.kept)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 3)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    (rank : finrank K (sharpRawAnchoredBalanced A b)+3=5)
    {g : Fin 18 → K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M : Finset K) (five : M.card=5) (model : ∀ a : K,a ∈ M ↔ originalLobattoClockD a=0)
    (seen : ∀ a ∈ M,¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a cut.val)
    (three : 3 ≤ (sharpNonmodelMarked A b w M cut).card) :
    cut.val=12 ∧ ∀ i : Fin 18,b i=0 → i<cut := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let Marks := sharpNonmodelMarked A b w M cut
  let F := Marks.erase 0
  let T := (physicalZeroSites b).filter (fun i=>i<cut)
  have w5 : w ∈ zeroSpace A 5 := by
    rw [pure]
    exact actual_chain_head_mem (diag c) U w 2
  have isForeign (x : K) (hx : x ∈ F) :
      x ≠ 0 ∧ originalLobattoClockD x ≠ 0 ∧ ¬blockMatch c w U x cut.val := by
    obtain ⟨x0,xm⟩ := Finset.mem_erase.mp hx
    obtain ⟨out,headRead⟩ := mem_sharpNonmodelMarked.mp xm
    exact ⟨x0,fun root=>out ((model x).mpr root),headRead⟩
  have coreCap := actual_qzero_distinct_nonzero_foreign_le_core_rank core late Qzero F (by
    intro x hx
    obtain ⟨x0,xD,fail⟩ := isForeign x hx
    exact ⟨x0,xD,event_clock_has_actual_measured_row fail⟩)
  change finrank K U+3=5 at rank
  have Fcap : F.card ≤ 2 := by change F.card ≤ finrank K U at coreCap; omega
  change 3 ≤ Marks.card at three
  have orig : (0:K) ∈ Marks := by
    by_contra no
    have eq : F=Marks := Finset.erase_eq_of_notMem no
    rw [eq] at Fcap
    omega
  have F2 : F.card=2 := by
    have d : F.card=Marks.card-1 := Finset.card_erase_of_mem orig
    omega
  have no0 : (0:K) ∉ M := fun h=>original_fixed_root_nonzero ((model 0).mp h) rfl
  have disj : Disjoint F (insert (0:K) M) := by
    apply Finset.disjoint_left.mpr
    intro a fa hit
    obtain ⟨a0,aD,_⟩ := isForeign a fa
    rcases Finset.mem_insert.mp hit with z|m
    · exact a0 z
    · exact aD ((model a).mp m)
  have one (a : K) (aM : a ∈ insert (0:K) M) :
      1 ≤ (T.filter (fun i=>c i=a)).card := by
    apply Finset.card_pos.mpr
    rcases Finset.mem_insert.mp aM with at0|m
    · subst a
      have fail := (mem_sharpNonmodelMarked.mp orig).2
      have existsRaw : ∃ i : Fin 18,i<cut ∧ c i=0 ∧ w i ≠ 0 := by
        by_contra none
        apply fail
        refine ⟨0,U.zero_mem,fun i hi zero=>?_⟩
        have eq : w i=0 := by by_contra nz; exact none ⟨i,hi,zero,nz⟩
        rw [eq,Pi.zero_apply]
      obtain ⟨i,early,zero,nonzero⟩ := existsRaw
      have raw : b i=0 :=
        (mul_eq_zero.mp (mem_ghostSpace.mp (allRaw w5) i)).resolve_right nonzero
      exact ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_physicalZeroSites.mpr raw,early⟩,zero⟩⟩
    · obtain ⟨i,early,raw,label⟩ := actual_qzero_each_observed_model_has_early_raw strict ho f6 allRaw
        late line head core Qzero ((model a).mp m) (seen a m)
      exact ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_physicalZeroSites.mpr raw,early⟩,label⟩⟩
  have two (a : K) (aF : a ∈ F) :
      2 ≤ (T.filter (fun i=>c i=a)).card := by
    obtain ⟨a0,aD,fail⟩ := isForeign a aF
    let r : K := 1-a
    have rOri : 1-r=a := by dsimp [r]; ring
    have read : fixedTerminalClockValue (1-r) ≠ 0 := by
      rw [rOri]
      exact mul_ne_zero a0 aD
    have rFail : ¬∃ u ∈ U,∀ i : Fin 18,i<cut → reflectedClock A i=r → u i=w i := by
      rintro ⟨u,uG,showHere⟩
      apply fail
      refine ⟨u,uG,fun i early label=>showHere i early ?_⟩
      change (1:K)-c i=1-a
      rw [label]
    obtain ⟨i,j,ne,ite,jte,bi,bj,_,_,il,jl⟩ :=
      actual_all_raw_zero_head_foreign_cost_two strict allRaw C.nonOrigin w5 core late Qzero read rFail
    change (1:K)-c i=1-a at il
    change (1:K)-c j=1-a at jl
    have aI : c i=a := by linear_combination -il
    have aJ : c j=a := by linear_combination -jl
    exact Finset.one_lt_card.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_physicalZeroSites.mpr bi,ite⟩,aI⟩,j,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_physicalZeroSites.mpr bj,jte⟩,aJ⟩,ne⟩
  have counted := finite_two_one_fibre_budget T c F (insert (0:K) M) disj two one
  rw [F2,Finset.card_insert_of_notMem no0,five] at counted
  have allCount := (actual_sharp_all_raw_census strict ho f6 allRaw).1
  have subset : T ⊆ physicalZeroSites b := Finset.filter_subset _ _
  have eq : T=physicalZeroSites b := Finset.eq_of_subset_of_card_le subset (by omega)
  have allRawEarly (i : Fin 18) (raw : b i=0) : i<cut := by
    have membership : i ∈ T := by rw [eq]; exact mem_physicalZeroSites.mpr raw
    exact (Finset.mem_filter.mp membership).2
  have none : sharpOmittedOriginalRows Ret=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have notKept := mem_sharpOmittedOriginalRows.mp hi
    have raw : b i=0 := not_not.mp (fun live=>notKept (Ret.living_kept live))
    exact notKept (keepEarly i (allRawEarly i raw))
  have exactCut := sharp_omissions_add_original_prefix Ret C keepEarly
  rw [none,Finset.card_empty,zero_add] at exactCut
  exact ⟨exactCut,allRawEarly⟩

#print axioms actual_qzero_rank_three_three_total_marks_raw_saturated
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
