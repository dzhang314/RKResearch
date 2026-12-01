module
public import ERK12WidthEighteenQZeroR3PostOpeningBudget

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Actual fifth model opening and the irreducible first mixed ties.
Unlike the older rank-three frame, existence of a later completion
is not needed to identify the ties at this prefix. -/
structure SharpQZeroFiveOpenings (A : Matrix (Fin 18) (Fin 18) K)
    (b w : Fin 18 → K) (cut : Fin 18) (M : Finset K) (r : ℕ) where
  last : Fin 18
  base : Fin 18
  step : base.val=last.val+1
  measured : base ≤ cut
  lastMem : nodes A last ∈ M
  lastFree : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) (nodes A last) last.val
  observedOthers : ∀ a ∈ M,a ≠ nodes A last →
    ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a last.val
  full : sharpModelOpened A b M base=M
  slope : K → K
  nz : ∀ a ∈ M,slope a ≠ 0
  tied : ∀ a ∈ M,blockMatch (nodes A) (1-slope a • w)
    (sharpRawAnchoredBalanced A b) a base.val ∧
      ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) a base.val
  baseEvents : sharpFixedOpeningEvents A b w M slope base=sharpNonmodelMarked A b w M last
  enough : r+1 ≤ (sharpFixedOpeningEvents A b w M slope cut).card

variable [CharZero K]

/-- All five literal first mixed slopes survive the first full
prefix even if every later residual event is a foreign mark. -/
theorem actual_qzero_select_literal_five_openings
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
    (M : Finset K) (five : M.card=5) (model : ∀ a : K,a ∈ M ↔ originalLobattoClockD a=0)
    (eventual : ∀ a ∈ M,¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a cut.val) :
    Nonempty (SharpQZeroFiveOpenings A b w cut M r) := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let Comp := sharpCompletedModelSites A b cut M
  let H := sharpNonmodelMarked A b w M cut
  have paid := actual_qzero_measured_completion_and_mark_budget strict ho f6 allRaw Ret C
    keepEarly late line head rank core Qzero M five model
  have room : 5 ≤ (sharpModelOpened A b M cut).card := by
    rw [←five]
    exact Finset.card_le_card (fun a aM=>mem_sharpModelOpened.mpr ⟨aM,eventual a aM⟩)
  obtain ⟨i,base,br,step,_,after,fresh,gain⟩ :=
    literal_clock_block_event_threshold (c:=c) (U:=U) (v:=sharpModelOpeningData M)
      cut (by decide : 0<5) room
  change (sharpModelOpened A b M base).card=5 at after
  change c i ∉ sharpModelOpened A b M i at fresh
  change sharpModelOpened A b M base=insert (c i) (sharpModelOpened A b M i) at gain
  have atBase : sharpModelOpened A b M base=M :=
    Finset.eq_of_subset_of_card_le (fun _ h=>(mem_sharpModelOpened.mp h).1) (by rw [after,five])
  have rowLabel : c i ∈ M := by
    rw [←atBase,gain]
    exact Finset.mem_insert_self _ _
  have free : blockMatch c 1 U (c i) i.val :=
    not_not.mp (fun h=>fresh (mem_sharpModelOpened.mpr ⟨rowLabel,h⟩))
  have other (a : K) (aM : a ∈ M) (off : a≠c i) : ¬blockMatch c 1 U a i.val := by
    have old := aM
    rw [←atBase,gain] at old
    exact (mem_sharpModelOpened.mp ((Finset.mem_insert.mp old).resolve_left off)).2
  have ile : i ≤ base := by change i.val≤base.val; rw [step]; exact Nat.le_succ _
  have sameHead : sharpNonmodelMarked A b w M base=sharpNonmodelMarked A b w M i :=
    sharp_model_row_leaves_nonmodel_head_events (b:=b) step rowLabel
  have cap (x : ClockSite c) (xM : (x:K) ∈ M) :
      ¬2≤sharpLocalNoncoreDebit A b base x := by
    have room := actual_qzero_free_cardinal_forbids_model_completion strict ho f6 allRaw
      (ile.trans br) br step.le late line head core Qzero ((model _).mp rowLabel) free x ((model _).mp xM)
    change sharpLocalNoncoreDebit A b base x≤1 at room
    omega
  have ties (a : K) (aM : a ∈ M) : ∃ z : K,z≠0 ∧
      blockMatch c (1-z • w) U a base.val ∧ ¬blockMatch c w U a base.val := by
    have now : ¬blockMatch c 1 U a base.val := by
      apply (mem_sharpModelOpened.mp (show a∈sharpModelOpened A b M base by rwa [atBase])).2
    obtain ⟨n,nL,earlier,new⟩ := exists_first_failed_actual_read now
    let ix : Fin 18 := ⟨n,nL.trans base.isLt⟩
    have ic : ix < cut := (show ix < base from nL).trans_le br
    obtain ⟨cl,_,active,z,z0,tie⟩ :=
      actual_qzero_first_model_constant_is_mixed strict ho f6 allRaw ic late line head
        core Qzero ((model a).mp aM) earlier new
    let x := clockLabel c ix
    have xa : (x:K)=a := cl
    have na : n+1≤base.val := Nat.succ_le_of_lt nL
    refine ⟨z,z0,?_,fun old=>active (blockMatch_of_earlier_prefix na old)⟩
    by_contra fail
    apply cap x (by rw [xa]; exact aM)
    apply (actual_all_raw_local_completion_iff strict ho f6 allRaw base
      (late.mono br) line head x).mpr
    intro p q hp
    rw [xa] at hp
    exact first_tie_failure_forces_independent_read na tie active fail p q hp
  choose q q0 qTie qActive using ties
  let z (a : K) : K := if ha : a ∈ M then q a ha else 0
  have support (a : K) (ha : a ∈ M) : z a≠0 := by simpa only [z,dite_eq_left ha] using q0 a ha
  have fixed (a : K) (ha : a ∈ M) :
      blockMatch c (1-z a • w) U a base.val ∧ ¬blockMatch c w U a base.val := by
    exact ⟨by simpa only [z,dite_eq_left ha] using qTie a ha,qActive a ha⟩
  let Event := sharpFixedOpeningEvents A b w M z
  have baseEvents : Event base=sharpNonmodelMarked A b w M i := by
    rw [←sameHead]
    ext a
    by_cases am : a ∈ M
    · exact ⟨fun ev=>((mem_sharp_fixed_opening_event_model am).mp ev (fixed a am).1).elim,
        fun ev=>((mem_sharpNonmodelMarked.mp ev).1 am).elim⟩
    · rw [mem_sharp_fixed_opening_event_foreign am,mem_sharpNonmodelMarked]
      simp only [am,not_false_eq_true,true_and]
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
  have enough : r+1≤(Event cut).card := by
    have h := Finset.card_le_card sub
    have lc : L.card=Comp.card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [Finset.card_union_of_disjoint disj,lc] at h
    exact paid.trans h
  exact ⟨⟨i,base,step,br,rowLabel,free,other,atBase,z,support,fixed,baseEvents,enough⟩⟩

#print axioms actual_qzero_select_literal_five_openings
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
