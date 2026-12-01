module
public import ERK12WidthEighteenQZeroMeasuredEventBudget
public import ERK12WidthEighteenClockEventGeometry

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A newly measured model clock cannot add a nonmodel head
mark on that very same physical row. -/
theorem sharp_model_row_leaves_nonmodel_head_events
    {M : Finset K} {w : Fin 18→K} {i o : Fin 18}
    (step : o.val=i.val+1) (atModel : nodes A i ∈ M) :
    sharpNonmodelMarked A b w M o=sharpNonmodelMarked A b w M i := by
  by_contra off
  have actual : clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b) (sharpNonmodelMarkData M w)
      (i.val+1)≠clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b) (sharpNonmodelMarkData M w)
      i.val := by rw [←step]; exact off
  have stop := (clock_block_event_set_grows_by_exactly_one i actual).2
  have grow : sharpNonmodelMarked A b w M o=insert (nodes A i) (sharpNonmodelMarked A b w M i) := by
    unfold sharpNonmodelMarked
    rw [step]
    exact stop
  have read : nodes A i ∈ sharpNonmodelMarked A b w M o := by
    rw [grow]
    exact Finset.mem_insert_self _ _
  exact (mem_sharpNonmodelMarked.mp read).1 atModel

structure SharpRankThreePostOpenFrame (A : Matrix (Fin 18) (Fin 18) K)
    (b w : Fin 18→K) (cut : Fin 18) (M : Finset K) where
  lastOpening : Fin 18
  base : Fin 18
  step : base.val=lastOpening.val+1
  measured : base ≤ cut
  modelOpenings : sharpModelOpened A b M base=M
  slope : K→K
  nonzero : ∀ x ∈ M,slope x ≠ 0
  tied : ∀ x ∈ M,
    blockMatch (nodes A) (1-slope x • w) (sharpRawAnchoredBalanced A b) x base.val ∧
    ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) x base.val
  fewAtBase : (sharpFixedOpeningEvents A b w M slope base).card ≤ 2
  enoughAtCut : 4 ≤ (sharpFixedOpeningEvents A b w M slope cut).card

variable [CharZero K]

/-- At length three the actual rank budget forces a completion
and thereby fixes the original slope data. At the literal
fifth opening at most two head marks have been paid, whereas
at the measured cut at least four actual events are recorded. -/
theorem actual_qzero_rank_three_postopen_frame
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i<cut→i ∈ Ret.kept)
    {η : Fin 18→K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {w : Fin 18→K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 3)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    (rank : finrank K (sharpRawAnchoredBalanced A b)+3=5)
    {g : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M : Finset K) (five : M.card=5) (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
    (eventual : ∀ x ∈ M,¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) x cut.val) :
    Nonempty (SharpRankThreePostOpenFrame A b w cut M) := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let Comp := sharpCompletedModelSites A b cut M
  let H := sharpNonmodelMarked A b w M cut
  have paid := actual_qzero_measured_completion_and_mark_budget strict ho f6 allRaw Ret C
    keepEarly late line head rank core Qzero M five model
  change 3+1 ≤ Comp.card+H.card at paid
  have hcap := actual_qzero_total_nonmodel_marks_le_core_add_one (w:=w) core late Qzero M model
  change H.card ≤ finrank K U+1 at hcap
  change finrank K U+3=5 at rank
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<Comp.card by omega)
  obtain ⟨T⟩ := actual_qzero_select_first_model_completion strict ho f6 allRaw late line head
    core Qzero M (fun x xm=>(model x).mp xm) ⟨x,mem_sharpCompletedModelSites.mp hx⟩
  have firstLE : T.inputStop ≤ T.outputStop := by
    change T.inputStop.val ≤ T.outputStop.val
    rw [T.successor]
    exact Nat.le_succ _
  have openIn : M ⊆ sharpModelOpened A b M T.inputStop :=
    fun x xm=>mem_sharpModelOpened.mpr ⟨xm,T.observed x xm⟩
  have room : 5 ≤ (sharpModelOpened A b M T.inputStop).card :=
    five.symm.le.trans (Finset.card_le_card openIn)
  obtain ⟨i,base,ble,step,before,after,_,gain⟩ :=
    literal_clock_block_event_threshold (c:=c) (U:=U) (v:=sharpModelOpeningData M)
      T.inputStop (by decide : 0<5) room
  change (sharpModelOpened A b M i).card+1=5 at before
  change (sharpModelOpened A b M base).card=5 at after
  change sharpModelOpened A b M base=insert (c i) (sharpModelOpened A b M i) at gain
  have br : base ≤ cut := ble.trans (firstLE.trans T.measured)
  have old : sharpModelOpened A b M i ⊆ M := fun _ h=>(mem_sharpModelOpened.mp h).1
  have atBase : sharpModelOpened A b M base=M :=
    Finset.eq_of_subset_of_card_le (fun _ h=>(mem_sharpModelOpened.mp h).1) (by rw [after,five])
  have rowLabel : c i ∈ M := by
    have inBase : c i ∈ sharpModelOpened A b M base := by rw [gain]; exact Finset.mem_insert_self _ _
    exact (mem_sharpModelOpened.mp inBase).1
  have notFull : ∃ γ ∈ M,γ ∉ sharpModelOpened A b M i := by
    by_contra none
    have sub : M ⊆ sharpModelOpened A b M i := by
      intro x xm
      by_contra absent
      exact none ⟨x,xm,absent⟩
    have p := Finset.card_le_card sub
    omega
  obtain ⟨γ,γM,still⟩ := notFull
  have free : blockMatch c 1 U γ i.val :=
    not_not.mp (fun h=>still (mem_sharpModelOpened.mpr ⟨γM,h⟩))
  have ile : i ≤ base := by change i.val ≤ base.val; rw [step]; exact Nat.le_succ _
  have few := actual_qzero_rank_three_at_most_two_marks_while_free strict ho f6 allRaw
    (ile.trans br) late line pure head core Qzero M five model eventual γM free
  have sameHead : sharpNonmodelMarked A b w M base=sharpNonmodelMarked A b w M i :=
    sharp_model_row_leaves_nonmodel_head_events (b:=b) step rowLabel
  have ties := actual_qzero_model_opening_ties_at_first_completion strict ho f6 allRaw late
    line head core Qzero (fun x hx=>(model x).mp hx) T
  choose q q0 head0 origTie tiedLater using ties
  let z (x : K) : K := if hx : x ∈ M then q x hx else 0
  have support (x : K) (hx : x ∈ M) : z x ≠ 0 := by simpa only [z,dif_pos hx] using q0 x hx
  have fixed (x : K) (hx : x ∈ M) :
      blockMatch c (1-z x • w) U x base.val ∧ ¬blockMatch c w U x base.val := by
    have h : blockMatch c (1-z x • w) U x T.inputStop.val := by
      simpa only [z,dif_pos hx] using origTie x hx
    have oldTie := blockMatch_of_earlier_prefix ble h
    refine ⟨oldTie,fun headHidden=>?_⟩
    have m : x ∈ sharpModelOpened A b M base := by rw [atBase]; exact hx
    have const := (mem_sharpModelOpened.mp m).2
    apply const
    have paid := blockMatch_add_read oldTie (blockMatch_smul_read (z x) headHidden)
    rw [sub_add_cancel] at paid
    exact paid
  let Event := sharpFixedOpeningEvents A b w M z
  have cap : (Event base).card ≤ 2 := by
    have eq : Event base=sharpNonmodelMarked A b w M base := by
      ext x
      by_cases xm : x ∈ M
      · exact ⟨fun ev=>((mem_sharp_fixed_opening_event_model xm).mp ev (fixed x xm).1).elim,
          fun ev=>((mem_sharpNonmodelMarked.mp ev).1 xm).elim⟩
      · rw [mem_sharp_fixed_opening_event_foreign xm,mem_sharpNonmodelMarked]
        simp only [xm,not_false_eq_true,true_and]
    rw [eq,sameHead]
    exact few
  let L := Comp.image (fun x : ClockSite c=>(x:K))
  have disj : Disjoint L H := by
    apply Finset.disjoint_left.mpr
    intro a ha hm
    obtain ⟨x,xc,rfl⟩ := Finset.mem_image.mp ha
    exact (mem_sharpNonmodelMarked.mp hm).1 (mem_sharpCompletedModelSites.mp xc).1
  have sub : L ∪ H ⊆ Event cut := by
    intro a ea
    rcases Finset.mem_union.mp ea with ac|am
    · obtain ⟨x,xc,rfl⟩ := Finset.mem_image.mp ac
      obtain ⟨xm,xd⟩ := mem_sharpCompletedModelSites.mp xc
      exact actual_completed_model_is_sharp_event strict ho f6 allRaw cut late line head z x xm xd
    · obtain ⟨outside,active⟩ := mem_sharpNonmodelMarked.mp am
      exact (mem_sharp_fixed_opening_event_foreign outside).mpr active
  have four : 4 ≤ (Event cut).card := by
    have h := Finset.card_le_card sub
    have lc : L.card=Comp.card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [Finset.card_union_of_disjoint disj,lc] at h
    omega
  exact ⟨⟨i,base,step,br,atBase,z,support,fixed,cap,four⟩⟩

/-- The authorized original measure has two successive genuine
clock events after the fifth opening, separated by genuine
plateaus and with no assumed endpoints or stage ordering. -/
theorem sharp_rank_three_postopen_two_actual_events
    {w : Fin 18→K} {cut : Fin 18} {M : Finset K}
    (T : SharpRankThreePostOpenFrame A b w cut M) :
    let E := sharpFixedOpeningEvents A b w M T.slope
    ∃ (i j u v : Fin 18),T.base ≤ i ∧ j ≤ u ∧ v ≤ cut ∧ j.val=i.val+1 ∧ v.val=u.val+1 ∧
      E i=E T.base ∧ nodes A i ∉ E i ∧ E j=insert (nodes A i) (E i) ∧
      E u=E j ∧ nodes A u ∉ E u ∧ E v=insert (nodes A u) (E u) := by
  dsimp only
  let E := sharpFixedOpeningEvents A b w M T.slope
  have more : E cut≠E T.base := by
    intro h
    have o := T.enoughAtCut
    have c := T.fewAtBase
    change 4 ≤ (E cut).card at o
    change (E T.base).card ≤ 2 at c
    rw [h] at o
    omega
  obtain ⟨i,j,ib,jc,first,eq0,off1,h1⟩ := sharp_fixed_event_next_literal_step T.measured more
  have extra : E cut≠E j := by
    intro same
    have size : (E j).card=(E T.base).card+1 := by
      change E i=E T.base at eq0
      change nodes A i ∉ E i at off1
      change E j=insert (nodes A i) (E i) at h1
      rw [h1,Finset.card_insert_of_notMem off1,eq0]
    have o := T.enoughAtCut
    have c := T.fewAtBase
    change 4 ≤ (E cut).card at o
    change (E T.base).card ≤ 2 at c
    rw [same] at o
    omega
  obtain ⟨u,v,uj,vc,last,eq1,off2,h2⟩ := sharp_fixed_event_next_literal_step jc extra
  exact ⟨i,j,u,v,ib,uj,vc,first,last,eq0,off1,h1,eq1,off2,h2⟩

#print axioms actual_qzero_rank_three_postopen_frame
#print axioms sharp_rank_three_postopen_two_actual_events
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
