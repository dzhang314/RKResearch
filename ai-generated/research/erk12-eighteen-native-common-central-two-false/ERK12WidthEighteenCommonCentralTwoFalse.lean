module
public import ERK12WidthEighteenCommonFreeResidualCapacity
public import ERK12WidthEighteenCommonTwoFreePaidExclusion
public import ERKNativeCommonCentralFreeBudget

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Two genuinely free shared model clocks are impossible at the
central original input with (m=r+3) and a following literal
event. The next row must open one and pays a saturated-output
primitive contradiction on four genuine fixed labels. -/
theorem actual_common_central_two_free_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut i o : Fin 18} (cutData : SharpRetainedCut Ret.kept cut)
    (spill : ActualSharpLateSpill A b cut) (oc : o≤cut) (step : o.val=i.val+1)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} {Q q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (qd : Q.natDegree≤r)
    (M J : Finset K) (five : M.card=5) (sub : J⊆M) (m0 : ∀ a∈M,a≠0)
    (model : ∀ a∈M,originalLobattoClockD a=0)
    (common : ∀ a : K,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q) (ordinaryGuard : ∀ a∈M \ J,q.eval a≠0)
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z)
    (pivot : ∀ a∈J,q.eval a-a*(originalDeflatedD M J).eval a*z a≠0)
    (r1 : 1≤r) (debt : q.natDegree+J.card≤r) :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w)
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
    (O i.val).card+(B i.val).card=r+3 →
    (O o.val).card+(B o.val).card=r+4 →
    (J \ O i.val).card=2 → False := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let v := commonOpeningFeature J w
  let x := commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)
  let O := clockBlockEventSet c U v
  let B := clockBlockEventSet c U x
  intro before after two
  change (O i.val).card+(B i.val).card=r+3 at before
  change (O o.val).card+(B o.val).card=r+4 at after
  change (J \ O i.val).card=2 at two
  have within (n : ℕ) : O n⊆J := fun _ m=>(mem_common_opening_event.mp m).1
  have cap : (J \ O o.val).Nonempty → (B o.val).card+J.card≤r+5 :=
    actual_common_free_residual_degree_capacity strict ho f6 allRaw Ret cutData spill oc
      late line pure head core rel qd M J five sub common ds qs debt ties
  have changed := common_central_two_unseen_forces_opening J (O i.val) (B i.val) (O o.val) (B o.val)
    (within _) before after two cap
  have doubled := common_two_clock_events_no_double_jump ties (sharpCoprimeNumeratorEventData Q w) i
  change O (i.val+1)=O i.val ∨ B (i.val+1)=B i.val at doubled
  rw [←step] at doubled
  have bEq : B o.val=B i.val := doubled.resolve_left changed
  have newO : O (i.val+1)≠O i.val := by rw [←step]; exact changed
  obtain ⟨fresh,oeq⟩ := clock_block_event_set_grows_by_exactly_one i newO
  change O (i.val+1)=insert (c i) (O i.val) at oeq
  rw [←step] at oeq
  have yes : c i∈O o.val := by rw [oeq]; exact Finset.mem_insert_self _ _
  have firstFree : c i∈J \ O i.val := Finset.mem_sdiff.mpr ⟨within _ yes,fresh⟩
  have os : (O o.val).card=(O i.val).card+1 := by
    rw [oeq,Finset.card_insert_of_notMem fresh]
  have ar := Finset.card_sdiff_of_subset (within i.val)
  have ao := Finset.card_sdiff_of_subset (within o.val)
  have oi := Finset.card_le_card (within i.val)
  have oo := Finset.card_le_card (within o.val)
  have one : (J \ O o.val).card=1 := by omega
  obtain ⟨d,dshape⟩ := Finset.card_eq_one.mp one
  have alive : d∈J \ O o.val := by rw [dshape]; exact Finset.mem_singleton_self _
  obtain ⟨dJ,dNo⟩ := Finset.mem_sdiff.mp alive
  have lastFree : d∈J \ O i.val := by
    refine Finset.mem_sdiff.mpr ⟨dJ,fun seen=>?_⟩
    apply dNo
    rw [oeq]
    exact Finset.mem_insert_of_mem seen
  have diff : c i≠d := fun e=>dNo (e ▸ yes)
  have io : i≤o := by change i.val ≤ o.val; omega
  have full : (B o.val).card+J.card=r+5 := by rw [bEq]; omega
  exact actual_common_two_free_opening_at_saturated_degree_false strict ho f6 allRaw
    io (by omega) (late.mono oc) line pure head core rel M J five sub m0 model common ds qs
    ordinaryGuard ties pivot r1 debt diff firstFree lastFree dshape full

/-- The exact central chart now leaves at most one unopened
common root, with both the crowding and the two-cardinal
obstructions paid on the original literal events. -/
theorem actual_common_central_unseen_card_le_one
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut i o : Fin 18} (cutData : SharpRetainedCut Ret.kept cut)
    (spill : ActualSharpLateSpill A b cut) (oc : o≤cut) (step : o.val=i.val+1)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} {Q q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (qd : Q.natDegree≤r)
    (M J : Finset K) (five : M.card=5) (sub : J⊆M) (m0 : ∀ a∈M,a≠0)
    (model : ∀ a∈M,originalLobattoClockD a=0)
    (common : ∀ a : K,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q) (ordinaryGuard : ∀ a∈M \ J,q.eval a≠0)
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z)
    (pivot : ∀ a∈J,q.eval a-a*(originalDeflatedD M J).eval a*z a≠0)
    (r1 : 1≤r) (debt : q.natDegree+J.card≤r) :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    let O := clockBlockEventSet c U (commonOpeningFeature J w)
    let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
    (O i.val).card+(B i.val).card=r+3 →
    (O o.val).card+(B o.val).card=r+4 →
    (J \ O i.val).card≤1 := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let O := clockBlockEventSet c U (commonOpeningFeature J w)
  let B := clockBlockEventSet c U (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w))
  intro old new
  change (O i.val).card+(B i.val).card=r+3 at old
  change (O o.val).card+(B o.val).card=r+4 at new
  change (J \ O i.val).card≤1
  have ic : i≤cut := (show i≤o from by change i.val ≤ o.val; omega).trans oc
  have cap : (J \ O i.val).Nonempty → (B i.val).card+J.card≤r+5 :=
    actual_common_free_residual_degree_capacity strict ho f6 allRaw Ret cutData spill ic
      late line pure head core rel qd M J five sub common ds qs debt ties
  have included : O i.val⊆J := fun _ h=>(mem_common_opening_event.mp h).1
  have le := common_central_unseen_card_le_two J (O i.val) (B i.val) included old cap
  by_contra over
  have two : (J \ O i.val).card=2 := by omega
  exact actual_common_central_two_free_false strict ho f6 allRaw Ret cutData spill oc step
    late line pure head core rel qd M J five sub m0 model common ds qs ordinaryGuard ties
    pivot r1 debt old new two

#print axioms actual_common_central_two_free_false
#print axioms actual_common_central_unseen_card_le_one
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
