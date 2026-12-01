module
public import ERK12WidthEighteenCommonAllBegunResidualFlag
public import ERK12WidthEighteenCommonFreeResidualForeign

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- If all five model weights have already been lost by a
budgeted prefix, go back to the last literal fixed residual.
Its earlier four fixed residuals themselves imply all common
heads had actually opened before this test: no free head can
coexist with one such fixed residual. The last surviving
cardinal cannot be paid into the zero support. -/
theorem actual_common_all_fixed_models_already_residual_false
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {hist : Fin 18} {η : Fin 18 → K} (late : LateAt hist.val η)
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
    let B := clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b)
      (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)) hist.val
    B.card+J.card≤r+5 → M⊆B → False := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let v := commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)
  let h := commonOpeningFeature J w
  let B := clockBlockEventSet c U v
  let O := clockBlockEventSet c U h
  let W := sharpCommonNumeratorWeight M J q z
  intro enough all
  change (B hist.val).card+J.card≤r+5 at enough
  change M⊆B hist.val at all
  obtain ⟨i,o,oc,jump,modelNew,fresh,shape,single⟩ :=
    literal_last_selected_clock_event (c:=c) (U:=U) (v:=v) (by omega : 0<M.card) all
  change B o.val=insert (c i) (B i.val) at shape
  change M \ B i.val={c i} at single
  have io : i≤o := by change i.val ≤ o.val; omega
  have ic : i≤hist := io.trans oc
  obtain ⟨y,ym,ynew⟩ := Finset.exists_mem_ne (show 1<M.card by omega) (c i)
  have seen : y∈B i.val := by
    by_contra h
    have inside : y∈M \ B i.val := Finset.mem_sdiff.mpr ⟨ym,h⟩
    rw [single,Finset.mem_singleton] at inside
    exact ynew inside
  have subset (n : ℕ) : O n⊆J := fun _ h=>(mem_common_opening_event.mp h).1
  have allOpen : O i.val=J := by
    refine Finset.Subset.antisymm (subset _) ?_
    intro a aj
    by_contra notO
    have still : blockMatch c w U a i.val :=
      not_not.mp (fun bad=>notO (mem_common_opening_event.mpr ⟨aj,bad⟩))
    exact actual_common_free_residual_events_are_foreign strict ho f6 allRaw (late.mono ic)
      line pure head core rel qd J common ties aj still y seen (model y ym)
  have allOut : O o.val=J := Finset.Subset.antisymm (subset _) (by
    rw [←allOpen]
    exact clock_block_event_set_mono c U h io)
  have grow : (B o.val).card=(B i.val).card+1 := by rw [shape,Finset.card_insert_of_notMem fresh]
  have corner : (B o.val).card≤(B hist.val).card :=
    Finset.card_le_card (clock_block_event_set_mono c U v oc)
  have bound : (B i.val).card+J.card≤r+4 := by omega
  let s := r+4-((B i.val).card+J.card)
  have budget : (B i.val).card+s+J.card=r+4 := by dsimp only [s]; omega
  let Z := clockGridWeight W (B i.val)
  have wn (x : K) (xm : x∈M) : W x≠0 :=
    sharp_common_base_weight_ne_zero M J q z xm (m0 x xm) ordinaryGuard pivot
  let S := M \ B i.val
  have subS : S⊆M := Finset.sdiff_subset
  have sz : S.card=1 := by change (M \ B i.val).card=1; rw [single,Finset.card_singleton]
  have active (x : K) (xm : x∈M) : x∈S ↔ Z x≠0 := by
    change x∈M \ B i.val ↔ clockGridWeight W (B i.val) x≠0
    rw [Finset.mem_sdiff,clock_grid_weight_ne_iff (B i.val) (wn x xm)]
    exact ⟨And.right,fun h=>⟨xm,h⟩⟩
  have dead : Z y=0 := by by_contra bad; exact ((clock_grid_weight_ne_iff (B i.val) (wn y ym)).mp bad) seen
  have pays := actual_common_all_begun_residual_flag strict ho f6 allRaw io
    (by omega) (late.mono oc) line pure head core rel M J five sub m0 common ds qs
    ordinaryGuard ties pivot r1 debt allOpen allOut fresh shape budget
  exact anchored_small_active_cardinal_exit M five model m0 Z (c i) s S subS active
    ⟨c i,Finset.mem_sdiff.mpr ⟨modelNew,fresh⟩⟩ (by omega) ym dead pays

#print axioms actual_common_all_fixed_models_already_residual_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
