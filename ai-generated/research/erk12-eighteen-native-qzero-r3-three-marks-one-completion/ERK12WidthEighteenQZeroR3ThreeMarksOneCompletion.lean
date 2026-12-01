module
public import ERK12WidthEighteenQZeroR3ThreeMarksRawSaturation
public import ERK12WidthEighteenRawFibreOneDebit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Three total head marks force exactly one genuine model
completion. Its literal physical completing row is the only
nonorigin early living stage, not merely a peer at its clock. -/
theorem actual_qzero_rank_three_three_total_marks_one_completion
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
    cut.val=12 ∧ (sharpCompletedModelSites A b cut M).card=1 ∧
      ∃ T : SharpFirstModelCompletion A b cut M,
        b T.inputStop ≠ 0 ∧ T.inputStop ≠ 0 ∧
        ∀ i : Fin 18,i<cut → b i ≠ 0 → i ≠ 0 → i=T.inputStop := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let L := (Finset.Iio cut).filter (fun i=>b i ≠ 0)
  let Other := L.erase 0
  let Complete := sharpCompletedModelSites A b cut M
  obtain ⟨twelve,allEarly⟩ :=
    actual_qzero_rank_three_three_total_marks_raw_saturated strict ho f6 allRaw Ret C keepEarly
      late line pure head rank core Qzero M five model seen three
  have raw : (Finset.Iio cut).filter (fun i=>b i=0)=physicalZeroSites b := by
    ext i
    constructor
    · intro hi
      exact mem_physicalZeroSites.mpr (Finset.mem_filter.mp hi).2
    · intro hi
      have bi := mem_physicalZeroSites.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr (allEarly i bi),bi⟩
  have rawCard := (actual_sharp_all_raw_census strict ho f6 allRaw).1
  have liveCard : L.card=2 := by
    have h := Finset.card_filter_add_card_filter_not (s:=Finset.Iio cut) (fun i=>b i=0)
    change ((Finset.Iio cut).filter (fun i=>b i=0)).card+L.card=(Finset.Iio cut).card at h
    rw [raw,rawCard,Fin.card_Iio,twelve] at h
    omega
  have b0 := actual_sharp_all_raw_origin_living strict ho f6 allRaw
  have l0 : (0:Fin 18) ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr ?_,b0⟩
    change 0<cut.val
    omega
  have Other1 : Other.card=1 := by
    change (L.erase 0).card=1
    rw [Finset.card_erase_of_mem l0,liveCard]
  have c0 : c 0=0 := by
    change (∑ j,A 0 j*(1:K))=0
    exact Finset.sum_eq_zero (fun j _=>by rw [strict 0 j (Fin.zero_le j),zero_mul])
  have labelToOther : Complete.image (fun x : ClockSite c=>(x:K)) ⊆ Other.image c := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨xm,two⟩ := mem_sharpCompletedModelSites.mp hx
    obtain ⟨i,early,clock,live⟩ := measured_two_read_fibre_needs_living_row b0 cut x two
    have notOrigin : i ≠ 0 := by
      intro eq
      rw [eq] at clock
      change c 0=(x:K) at clock
      rw [c0] at clock
      exact original_fixed_root_nonzero ((model _).mp xm) clock.symm
    exact Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr
      ⟨notOrigin,Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr early,live⟩⟩,clock⟩
  have upper := (Finset.card_le_card labelToOther).trans
    (Finset.card_image_le (s:=Other) (f:=c))
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Other1] at upper
  have marks := actual_qzero_total_nonmodel_marks_le_core_add_one (w:=w) core late Qzero M model
  have events := actual_qzero_measured_completion_and_mark_budget strict ho f6 allRaw Ret C
    keepEarly late line head rank core Qzero M five model
  change 3+1 ≤ Complete.card+(sharpNonmodelMarked A b w M cut).card at events
  have equality : Complete.card=1 := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<Complete.card by omega)
  obtain ⟨T⟩ := actual_qzero_select_first_model_completion strict ho f6 allRaw late line head
    core Qzero M (fun a ha=>(model a).mp ha) ⟨x,mem_sharpCompletedModelSites.mp hx⟩
  obtain ⟨i,early,clock,live⟩ := measured_two_read_fibre_needs_living_row b0 T.outputStop T.completion T.completes
  have iLE : i ≤ T.inputStop := by
    change i.val ≤ T.inputStop.val
    change i.val < T.outputStop.val at early
    rw [T.successor] at early
    exact Nat.le_of_lt_succ early
  have i0 : i ≠ 0 := by
    intro eq
    rw [eq] at clock
    change c 0=(T.completion:K) at clock
    rw [c0] at clock
    exact original_fixed_root_nonzero ((model _).mp T.completionModel) clock.symm
  have w5 : w ∈ zeroSpace A 5 := by rw [pure]; exact actual_chain_head_mem (diag c) U w 2
  have read0 : w i=0 :=
    (mul_eq_zero.mp (mem_ghostSpace.mp (allRaw w5) i)).resolve_left live
  have irow : i=T.inputStop := by
    by_contra other
    have lt := lt_of_le_of_ne iLE other
    obtain ⟨z,_,_,tie,_⟩ := actual_qzero_model_opening_ties_at_first_completion strict ho f6
      allRaw late line head core Qzero (fun a ha=>(model a).mp ha) T
      (T.completion:K) T.completionModel
    obtain ⟨v,vU,matchAt⟩ := tie
    have raw := (mem_sharpRawAnchoredBalanced.mp vU).1.1
    have vz : v i=0 := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left live
    have e := matchAt i lt clock
    rw [vz,Pi.sub_apply,Pi.one_apply,Pi.smul_apply,read0,smul_zero,sub_zero] at e
    exact zero_ne_one e
  have liveRow : b T.inputStop ≠ 0 := irow ▸ live
  have nonorig : T.inputStop ≠ 0 := irow ▸ i0
  have ip : T.inputStop < cut := by
    have h : T.inputStop < T.outputStop := by
      change T.inputStop.val<T.outputStop.val
      rw [T.successor]
      exact Nat.lt_succ_self _
    exact h.trans_le T.measured
  have member : T.inputStop ∈ Other := Finset.mem_erase.mpr
    ⟨nonorig,Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr ip,liveRow⟩⟩
  refine ⟨twelve,equality,T,liveRow,nonorig,fun j jlt jl j0=>?_⟩
  exact Finset.card_le_one.mp Other1.le j (Finset.mem_erase.mpr
    ⟨j0,Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr jlt,jl⟩⟩) T.inputStop member

#print axioms actual_qzero_rank_three_three_total_marks_one_completion
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
