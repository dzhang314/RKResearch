module
public import ERKNativeClockBlockEventThreshold
public import ERK12WidthEighteenQZeroR3ThreeMarksBeforeFourth
public import ERK12WidthEighteenQZeroR3ThirdMarkAfterFourth
public import ERK12WidthEighteenQZeroRealModels

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def sharpModelOpeningData (M : Finset K) (x : K) : Fin 18→K := if x ∈ M then 1 else 0

def sharpNonmodelMarkData (M : Finset K) (w : Fin 18→K) (x : K) : Fin 18→K :=
  if x ∈ M then 0 else w

def sharpModelOpened (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (M : Finset K) (n : Fin 18) : Finset K :=
  clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b) (sharpModelOpeningData M) n.val

def sharpNonmodelMarked (A : Matrix (Fin 18) (Fin 18) K) (b w : Fin 18→K)
    (M : Finset K) (n : Fin 18) : Finset K :=
  clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b) (sharpNonmodelMarkData M w) n.val

theorem mem_sharpModelOpened {M : Finset K} {n : Fin 18} {a : K} :
    a ∈ sharpModelOpened A b M n ↔ a ∈ M ∧
      ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a n.val := by
  rw [sharpModelOpened,mem_clock_block_event_set,sharpModelOpeningData]
  by_cases am : a ∈ M
  · simp only [am,ite_eq_left,true_and]
  · simp only [am,ite_eq_right,false_and]
    exact iff_false_intro (not_not.mpr blockMatch_zero_read)

theorem mem_sharpNonmodelMarked {M : Finset K} {n : Fin 18} {a : K} {w : Fin 18→K} :
    a ∈ sharpNonmodelMarked A b w M n ↔ a ∉ M ∧
      ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) a n.val := by
  rw [sharpNonmodelMarked,mem_clock_block_event_set,sharpNonmodelMarkData]
  by_cases am : a ∈ M
  · simp only [am,ite_eq_left,not_true_eq_false,false_and]
    exact iff_false_intro (not_not.mpr blockMatch_zero_read)
  · simp only [am,ite_eq_right,not_false_eq_true,true_and]

/-- If a new literal row is not a model clock then none of the
model scalar-opening events changes on that one-row step. -/
theorem sharp_nonmodel_row_leaves_model_open_events
    {M : Finset K} {i o : Fin 18} (step : o.val=i.val+1) (off : nodes A i ∉ M) :
    sharpModelOpened A b M o=sharpModelOpened A b M i := by
  by_contra ne
  have e : clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b) (sharpModelOpeningData M)
      (i.val+1)≠clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b) (sharpModelOpeningData M)
      i.val := by rw [←step]; exact ne
  have new := (clock_block_event_set_grows_by_exactly_one i e).2
  have grew : sharpModelOpened A b M o=insert (nodes A i) (sharpModelOpened A b M i) := by
    unfold sharpModelOpened
    rw [step]
    exact new
  apply off
  have seen : (nodes A i) ∈ sharpModelOpened A b M o := by
    rw [grew]
    exact Finset.mem_insert_self _ _
  exact (mem_sharpModelOpened.mp seen).1

variable [CharZero K]

/-- Both literal placements of the third nonmodel mark are
covered. If any model is still free at an actual measured prefix,
there are at most two seen nonmodel head labels in that prefix.
All five eventual observations are measured, not artificial. -/
theorem actual_qzero_rank_three_at_most_two_marks_while_free
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    {cut stop : Fin 18} (le : stop ≤ cut)
    {η : Fin 18→K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {w : Fin 18→K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 3)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    {g : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (M : Finset K) (five : M.card=5) (model : ∀ x : K,x ∈ M ↔ originalLobattoClockD x=0)
    (eventual : ∀ x ∈ M,¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) x cut.val)
    {γ : K} (γM : γ ∈ M)
    (free : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ stop.val) :
    (sharpNonmodelMarked A b w M stop).card ≤ 2 := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let Opens := sharpModelOpened A b M
  let Marks := sharpNonmodelMarked A b w M
  have opensMono (n m : Fin 18) (h : n ≤ m) : Opens n ⊆ Opens m :=
    clock_block_event_set_mono c U (sharpModelOpeningData M) h
  have marksMono (n m : Fin 18) (h : n ≤ m) : Marks n ⊆ Marks m :=
    clock_block_event_set_mono c U (sharpNonmodelMarkData M w) h
  have allOpen (n : Fin 18) : Opens n ⊆ M := fun _ ea=>(mem_sharpModelOpened.mp ea).1
  by_contra tooMany
  change ¬(Marks stop).card ≤ 2 at tooMany
  have plenty : 3 ≤ (Marks stop).card := by omega
  obtain ⟨im,om,omLE,markStep,mTwo,mThree,mFresh,mInsert⟩ :=
    literal_clock_block_event_threshold (c:=c) (U:=U) (v:=sharpNonmodelMarkData M w)
      stop (by decide : 0<3) plenty
  have smallBefore : (Marks im).card=2 := by
    change (Marks im).card+1=3 at mTwo
    omega
  change (Marks om).card=3 at mThree
  change c im ∉ Marks im at mFresh
  change Marks om=insert (c im) (Marks im) at mInsert
  have imLEom : im ≤ om := by change im.val ≤ om.val; rw [markStep]; exact Nat.le_succ _
  have imLEstop := imLEom.trans omLE
  have aMark : c im ∈ Marks om := by rw [mInsert]; exact Finset.mem_insert_self _ _
  have aForeign : c im ∉ M := (mem_sharpNonmodelMarked.mp aMark).1
  have aD : originalLobattoClockD (c im) ≠ 0 := fun h=>aForeign ((model (c im)).mpr h)
  have stillFree : blockMatch c 1 U γ im.val := blockMatch_of_earlier_prefix imLEstop free
  have noGain : Opens om=Opens im :=
    sharp_nonmodel_row_leaves_model_open_events (b:=b) markStep aForeign
  have imInside : Opens im ⊆ M.erase γ := by
    intro x hx
    obtain ⟨xm,old⟩ := mem_sharpModelOpened.mp hx
    apply Finset.mem_erase.mpr
    refine ⟨fun e=>old (by rw [e]; exact stillFree),xm⟩
  have erase4 : (M.erase γ).card=4 := by rw [Finset.card_erase_of_mem γM,five]
  have cap := Finset.card_le_card imInside
  rw [erase4] at cap
  by_cases exactly : (Opens im).card=4
  · have same : Opens im=M.erase γ :=
      Finset.eq_of_subset_of_card_le imInside (by rw [exactly,erase4])
    exact False.elim (actual_qzero_rank_three_third_mark_after_fourth_false strict ho f6 allRaw
      (omLE.trans le) markStep late line pure head core Qzero M (Marks im) five smallBefore
      model γM aD mFresh stillFree (eventual γ γM)
      (fun x xm xγ=>by
        have e : x ∈ Opens im := by rw [same]; exact Finset.mem_erase.mpr ⟨xγ,xm⟩
        exact (mem_sharpModelOpened.mp e).2)
      (fun x hx=>by
        obtain ⟨notM,n⟩ := mem_sharpNonmodelMarked.mp hx
        exact ⟨fun rr=>notM ((model x).mpr rr),n⟩)
      (fun x xd hn=>not_not.mp (fun n=>hn
        (mem_sharpNonmodelMarked.mpr ⟨fun xM=>xd ((model x).mp xM),n⟩)))
      (mem_sharpNonmodelMarked.mp aMark).2)
  · have only3 : (Opens om).card ≤ 3 := by rw [noGain]; omega
    have allAtCut : M ⊆ Opens cut := fun x hx=>mem_sharpModelOpened.mpr ⟨hx,eventual x hx⟩
    have enough : 4 ≤ (Opens cut).card := by
      have h := Finset.card_le_card allAtCut
      omega
    obtain ⟨io,oo,ooLE,openStep,preCount,postCount,_,_⟩ :=
      literal_clock_block_event_threshold (c:=c) (U:=U) (v:=sharpModelOpeningData M)
        cut (by decide : 0<4) enough
    change (Opens io).card+1=4 at preCount
    change (Opens oo).card=4 at postCount
    have earlier : om < oo := by
      by_contra slow
      have count := Finset.card_le_card (opensMono oo om (le_of_not_gt slow))
      rw [postCount] at count
      omega
    have marksReady : om ≤ io := by
      change om.val ≤ io.val
      change om.val<oo.val at earlier
      omega
    let Free := M \ Opens io
    have freeCount : Free.card=2 := by
      change (M \ Opens io).card=2
      rw [Finset.card_sdiff_of_subset (allOpen io),five]
      omega
    obtain ⟨x,xf,y,yf,ne⟩ := Finset.one_lt_card.mp (show 1<Free.card by omega)
    obtain ⟨xm,xn⟩ := Finset.mem_sdiff.mp xf
    obtain ⟨ym,yn⟩ := Finset.mem_sdiff.mp yf
    have freeX : blockMatch c 1 U x io.val :=
      not_not.mp (fun h=>xn (mem_sharpModelOpened.mpr ⟨xm,h⟩))
    have freeY : blockMatch c 1 U y io.val :=
      not_not.mp (fun h=>yn (mem_sharpModelOpened.mpr ⟨ym,h⟩))
    exact False.elim (actual_qzero_rank_three_two_free_after_three_marks_false strict ho f6 allRaw
      ooLE openStep late line head core Qzero (Marks om) (Opens oo) mThree postCount
      (fun x hx=>by
        obtain ⟨xM,head⟩ := mem_sharpNonmodelMarked.mp (marksMono om io marksReady hx)
        exact ⟨fun root=>xM ((model x).mpr root),head⟩)
      (fun x hx=>by
        obtain ⟨xM,seen⟩ := mem_sharpModelOpened.mp hx
        exact ⟨(model x).mp xM,seen⟩)
      ((model x).mp xm) ((model y).mp ym) ne freeX freeY)

/-- Real actual rank-three three-early-mark obstruction with the
five eventual fixed observations derived from the original frame. -/
theorem actual_real_qzero_rank_three_at_most_two_marks_while_free
    {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut stop : Fin 18}
    (cutReal : SharpRetainedCut Ret.kept cut) (keepEarly : ∀ i : Fin 18,i<cut→i ∈ Ret.kept)
    (le : stop ≤ cut) (spill : ActualSharpLateSpill A b cut)
    {η : Fin 18→ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ ℝ∙η)
    {w : Fin 18→ℝ}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 3)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (3+1))
    (rank : finrank ℝ (sharpRawAnchoredBalanced A b)+3=5)
    {g : Fin 18→ℝ} {α : ℝ} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    {γ : ℝ} (root : originalLobattoClockD γ=0)
    (free : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ stop.val) :
    ∃ M : Finset ℝ,M.card=5 ∧ (∀ x : ℝ,x ∈ M ↔ originalLobattoClockD x=0) ∧
      (sharpNonmodelMarked A b w M stop).card ≤ 2 := by
  obtain ⟨M,five,model,seen⟩ := actual_real_qzero_all_five_constants strict ho f6 allRaw Ret
    cutReal keepEarly spill late line head rank core Qzero
  exact ⟨M,five,model,actual_qzero_rank_three_at_most_two_marks_while_free strict ho f6
    allRaw le late line pure head core Qzero M five model seen ((model γ).mpr root) free⟩

#print axioms actual_qzero_rank_three_at_most_two_marks_while_free
#print axioms actual_real_qzero_rank_three_at_most_two_marks_while_free
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
