module
public import ERK12WidthEighteenCommonCardinalExits
public import ERK12WidthEighteenSpreadCommonCardinalPayment

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- If both features are clear before the actual first scalar
failure at a common model clock, the head must fail there
at the same original cut. Otherwise its nonzero diagonal
cardinal primitive would have to clear a paid scalar read. -/
theorem actual_spread_common_first_scalar_failure_needs_head
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {inputStop outputStop : Fin 18} (le : inputStop≤outputStop)
    (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18 → K} (late : LateAt outputStop.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α γ : K} {Q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (root : originalLobattoClockD γ=0) (common : Q.eval γ=0) (qd : Q.natDegree≤r)
    (oneOld : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ inputStop.val)
    (headOld : blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) γ inputStop.val)
    (oneFail : ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) γ outputStop.val) :
    ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) γ outputStop.val := by
  intro clear
  obtain ⟨p,pd,deflated⟩ := common_cardinal_head_companion Q common qd
  have both := blockMatch_add_read (blockMatch_smul_read ((cardinalInput γ).eval γ) oneOld)
    (blockMatch_smul_read (p.eval γ) headOld)
  obtain ⟨R,_,reads⟩ := actual_spread_common_cardinal_paid_read strict ho f6 le step late line
    pure head core rel root pd deflated both
  have obs := blockMatch_add_read (reads γ) (blockMatch_smul_read (R.eval γ) clear)
  rw [sub_add_cancel] at obs
  exact oneFail ((blockMatch_nonzero_smul_read (cardinal_input_primitive_nonzero γ γ root root)).mp obs)

/-- Any genuinely independent pair of feature tests on either
fixed model clock blocks a localized cardinal from clearing
the earlier prefix. This pays its off-diagonal as well as its
diagonal fixed primitive; no reverse order is required. -/
theorem actual_spread_common_cardinal_cannot_reach_completed_model
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {inputStop outputStop : Fin 18} (le : inputStop≤outputStop)
    (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18 → K} (late : LateAt outputStop.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α γ ξ : K} {Q p : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (root : originalLobattoClockD γ=0)
    (finishRoot : originalLobattoClockD ξ=0)
    (pd : p.degree<(r:WithBot ℕ))
    (deflated : ((X:K[X])-C γ)*p= -(C ((132:K)^3)*Q))
    (atCommon : blockMatch (nodes A) ((cardinalInput γ).eval γ • (1:Fin 18→K)+p.eval γ • w)
      (sharpRawAnchoredBalanced A b) γ inputStop.val)
    (independent : ∀ p q : K,blockMatch (nodes A) (p • (1:Fin 18→K)+q • w)
      (sharpRawAnchoredBalanced A b) ξ outputStop.val → p=0 ∧ q=0) : False := by
  obtain ⟨R,_,reads⟩ := actual_spread_common_cardinal_paid_read strict ho f6 le step late line
    pure head core rel root pd deflated atCommon
  have obs := reads ξ
  rw [sub_eq_add_neg,←neg_smul] at obs
  exact cardinal_input_primitive_nonzero γ ξ root finishRoot ((independent _ _ obs).1)

#print axioms actual_spread_common_first_scalar_failure_needs_head
#print axioms actual_spread_common_cardinal_cannot_reach_completed_model
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
