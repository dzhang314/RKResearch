module
public import ERK12WidthEighteenQZeroR3MarkedChronology
public import ERKNativeRankFourCompletionCapacity
public import ERK12WidthEighteenQZeroCoreForeignBound

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def sharpCompletedModelSites (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (cut : Fin 18) (M : Finset K) : Finset (ClockSite (nodes A)) :=
  Finset.univ.filter (fun x=>(x:K) ∈ M ∧ 2 ≤ sharpLocalNoncoreDebit A b cut x)

theorem mem_sharpCompletedModelSites {cut : Fin 18} {M : Finset K}
    {x : ClockSite (nodes A)} :
    x ∈ sharpCompletedModelSites A b cut M ↔ (x:K) ∈ M ∧ 2 ≤ sharpLocalNoncoreDebit A b cut x := by
  simp [sharpCompletedModelSites]

/-- Direct actual local-rank cost, before any chronology of
those events is selected. Five model constants and the
numerical origin consume at most six first scalar debits.
The rest are literal independent model completions or
detected nonmodel head marks, including at numeric zero. -/
theorem actual_qzero_measured_completion_and_mark_budget
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i<cut→i ∈ Ret.kept)
    {η : Fin 18→K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18→K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (rank : finrank K (sharpRawAnchoredBalanced A b)+r=5)
    {g : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M : Finset K) (five : M.card=5) (model : ∀ a : K,a ∈ M ↔ originalLobattoClockD a=0) :
    r+1 ≤ (sharpCompletedModelSites A b cut M).card+(sharpNonmodelMarked A b w M cut).card := by
  let c := nodes A
  let G := sharpRawAnchoredBalanced A b
  let D := sharpLocalNoncoreDebit A b cut
  let Complete := sharpCompletedModelSites A b cut M
  let Marks := sharpNonmodelMarked A b w M cut
  have pointwise (x : ClockSite c) : D x ≤ (if (x:K) ∈ M then 1 else 0)+
      (if (x:K)=0 then 1 else 0)+(if x ∈ Complete then 1 else 0)+
      (if (x:K) ∈ Marks then 1 else 0) := by
    let L := sharpPrefixFibreRead A cut x
    let U := G.map L
    let E := (treeSpace A 6).map L
    have span : E ≤ (U ⊔ K∙L 1) ⊔ K∙L w :=
      actual_all_raw_prefix_local_two_read_span strict ho f6 allRaw cut late line head x
    have cap : D x ≤ 2 := two_vector_capacity span
    by_cases root : (x:K) ∈ M
    · rw [ite_eq_left root]
      by_cases complete : x ∈ Complete
      · rw [ite_eq_left complete]
        omega
      · have not2 : ¬2 ≤ D x := by
          intro too
          apply complete
          exact mem_sharpCompletedModelSites.mpr ⟨root,too⟩
        rw [ite_eq_right complete]
        omega
    · by_cases mark : (x:K) ∈ Marks
      · rw [ite_eq_left mark]
        by_cases z : (x:K)=0
        · rw [ite_eq_left z]
          omega
        · have scalar : L 1 ∈ U := (sharp_blockMatch_iff_fibre_read cut x G 1).mp
            (actual_qzero_nonmodel_constant_matches core late Qzero z
              (fun h=>root ((model (x:K)).mpr h)))
          have one : D x ≤ 1 := two_vector_capacity_of_scalar_clear span scalar
          omega
      · rw [ite_eq_right mark]
        have clear : blockMatch c w G (x:K) cut.val := not_not.mp (fun fail=>mark
          (mem_sharpNonmodelMarked.mpr ⟨root,fail⟩))
        have W : L w ∈ U := (sharp_blockMatch_iff_fibre_read cut x G w).mp clear
        by_cases z : (x:K)=0
        · rw [ite_eq_left z]
          have one : D x ≤ 1 := two_vector_capacity_of_head_clear span W
          omega
        · have scalar : L 1 ∈ U := (sharp_blockMatch_iff_fibre_read cut x G 1).mp
            (actual_qzero_nonmodel_constant_matches core late Qzero z
              (fun h=>root ((model (x:K)).mpr h)))
          have zero : D x=0 := two_vector_capacity_of_both_clear span scalar W
          rw [zero]
          exact Nat.zero_le _
  have lower : 7+r ≤ ∑ x : ClockSite c,D x := by
    have bound := sharp_original_prefix_noncore_budget Ret C keepEarly rank
    have total := sharp_local_noncore_debit_total strict ho f6 cut
    change (∑ x : ClockSite c,D x)=cut.val-finrank K (G.map
      (restrictStageColumns (Finset.Iio cut))) at total
    change (6+r)+finrank K (G.map (restrictStageColumns (Finset.Iio cut))) ≤ cut.val-1 at bound
    rw [total]
    omega
  have upper := Finset.sum_le_sum (s:=(Finset.univ:Finset (ClockSite c))) (fun x _=>pointwise x)
  have completions : (∑ x : ClockSite c,if x ∈ Complete then (1:ℕ) else 0)=Complete.card := by
    have sub : (Finset.univ:Finset (ClockSite c)).filter (fun x=>x ∈ Complete)=Complete := by
      ext x
      exact ⟨fun h=>(Finset.mem_filter.mp h).2,
        fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    rw [←Finset.sum_filter,sub]
    simp only [Finset.sum_const,smul_eq_mul,mul_one]
  have modelCap := finite_injective_label_indicator_le (fun x : ClockSite c=>(x:K))
    Subtype.val_injective M
  have originCap : (∑ x : ClockSite c,if (x:K)=0 then (1:ℕ) else 0)≤1 := by
    simpa only [Finset.mem_singleton,Finset.card_singleton] using finite_injective_label_indicator_le (fun x : ClockSite c=>(x:K))
      Subtype.val_injective ({0}:Finset K)
  have markCap := finite_injective_label_indicator_le (fun x : ClockSite c=>(x:K))
    Subtype.val_injective Marks
  simp only [Finset.sum_add_distrib,completions] at upper
  change r+1 ≤ Complete.card+Marks.card
  omega

/-- No occurrence of a model slope is needed to charge total
measured nonmodel marks. Nonzero lies in the true core-label
budget; numeric zero can add just one further mark. -/
theorem actual_qzero_total_nonmodel_marks_le_core_add_one
    {cut : Fin 18} {w g η : Fin 18→K} {α : K}
    (core : g ∈ sharpRawAnchoredBalanced A b) (late : LateAt cut.val η)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M : Finset K) (model : ∀ a : K,a ∈ M ↔ originalLobattoClockD a=0) :
    (sharpNonmodelMarked A b w M cut).card ≤ finrank K (sharpRawAnchoredBalanced A b)+1 := by
  let Marks := sharpNonmodelMarked A b w M cut
  have cap := actual_qzero_distinct_nonzero_foreign_le_core_rank core late Qzero (Marks.erase 0) (by
    intro a ha
    obtain ⟨a0,seen⟩ := Finset.mem_erase.mp ha
    obtain ⟨outside,fail⟩ := mem_sharpNonmodelMarked.mp seen
    obtain ⟨i,early,clock⟩ := event_clock_has_actual_measured_row fail
    exact ⟨a0,fun d=>outside ((model a).mpr d),i,early,clock⟩)
  change Marks.card ≤ finrank K (sharpRawAnchoredBalanced A b)+1
  by_cases zero : (0:K) ∈ Marks
  · rw [Finset.card_erase_of_mem zero] at cap
    omega
  · rw [Finset.erase_eq_of_notMem zero] at cap
    omega

#print axioms actual_qzero_measured_completion_and_mark_budget
#print axioms actual_qzero_total_nonmodel_marks_le_core_add_one
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
