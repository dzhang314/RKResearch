module
public import ERKNativeCommonTwoEventClock
public import ERK12WidthEighteenSpreadCommonFirstOpening
public import ERK12WidthEighteenSpreadCommonCardinalNoClear
public import ERK12NativeCommonTieNormalization

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Choose a single scalar/head tie at the actual first row of
each genuine common clock. The scheme carries the checked nonzero
normalized pivots, and each head has actually opened by the same
measured cut. It does not make any later completion assumed. -/
theorem actual_spread_common_opening_scheme
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (cutData : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i ∈ Ret.kept)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α : K} {Q q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (qd : Q.natDegree≤r)
    (rank : finrank K (sharpRawAnchoredBalanced A b)+r=5)
    (M J : Finset K) (five : M.card=5) (sub : J⊆M) (nonzero : ∀ a∈J,a≠0)
    (model : ∀ a : K,a∈M ↔ originalLobattoClockD a=0)
    (common : ∀ a : K,a∈J ↔ originalLobattoClockD a=0 ∧ Q.eval a=0)
    (ds : originalLobattoPolynomial (K:=K)=finiteClockFactors J*originalDeflatedD M J)
    (qs : Q=finiteClockFactors J*q)
    (debt : q.natDegree+J.card≤r) (guard : ∀ a∈M \ J,q.eval a≠0) (leftOver : J.card<5) :
    let c := nodes A
    let U := sharpRawAnchoredBalanced A b
    ∃ z : K→K,ActualCommonFirstTies c U J w z ∧
      ∀ a∈J,a∈clockBlockEventSet c U (commonOpeningFeature J w) cut.val ∧
        q.eval a-a*(originalDeflatedD M J).eval a*z a≠0 := by
  dsimp only
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  have chosen (a : J) : ∃ s : K,
      (∃ i : Fin 18,blockMatch c 1 U a.val i.val ∧ blockMatch c w U a.val i.val ∧
        ¬blockMatch c w U a.val (i.val+1) ∧ blockMatch c (1-s • w) U a.val (i.val+1)) ∧
      a.val∈clockBlockEventSet c U (commonOpeningFeature J w) cut.val ∧
        q.eval a.val-a.val*(originalDeflatedD M J).eval a.val*s≠0 := by
    obtain ⟨root,zero⟩ := (common a.val).mp a.property
    obtain ⟨p,pd,comp⟩ := common_cardinal_head_companion Q zero qd
    have noClear := actual_spread_common_cardinal_not_clearable strict ho f6 Ret cutData keepEarly
      late line pure head rank core rel root pd comp M J five sub model common ds qs debt guard leftOver
    obtain ⟨i,o,oc,step,_,oldOne,oldHead,loud,s,tie,transverse⟩ :=
      actual_spread_common_clock_has_transverse_first_opening strict ho f6 late
        line pure head core rel root qd zero pd comp noClear
    have D0 := (original_deflated_D_eval_ne_iff M J a.val).mpr
      (fun label=>(Finset.mem_sdiff.mp label).2 a.property)
    have pivot := common_tie_normalized_pivot_ne_zero M J Q q (finiteClockFactors J) p
      root (nonzero a.val a.property) D0 ds qs comp tie loud transverse
    have ends : ¬blockMatch c w U a.val cut.val :=
      fun matchEnd=>loud (blockMatch_of_earlier_prefix oc matchEnd)
    refine ⟨s,⟨i,oldOne,oldHead,?_,?_⟩,mem_common_opening_event.mpr ⟨a.property,ends⟩,pivot⟩
    · rw [←step]; exact loud
    · rw [←step]; exact tie
  choose s words using chosen
  let z (a : K) : K := if h : a∈J then s ⟨a,h⟩ else 0
  refine ⟨z,?_,?_⟩
  · intro a aJ
    simpa only [z,dite_eq_left aJ] using (words ⟨a,aJ⟩).1
  · intro a aJ
    simpa only [z,dite_eq_left aJ] using (words ⟨a,aJ⟩).2

#print axioms actual_spread_common_opening_scheme
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
