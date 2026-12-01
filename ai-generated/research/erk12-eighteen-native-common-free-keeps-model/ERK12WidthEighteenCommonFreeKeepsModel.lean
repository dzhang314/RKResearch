module
public import ERK12WidthEighteenCommonCardinalExits

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A still clear common cardinal physically pays an off-own
primitive at any noncommon fixed model clock. Such a clock's
head clears via the original relation, so its constant cannot
already be loud. Together with the completed-model gate this
rules out a free axis beside any missing fixed model. -/
theorem actual_common_cardinal_keeps_noncommon_model_constant_clear
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    {inputStop outputStop : Fin 18} (le : inputStop≤outputStop)
    (step : outputStop.val ≤ inputStop.val+1)
    {η : Fin 18 → K} (late : LateAt outputStop.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w r)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18→K} {α γ ξ : K} {Q p : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q) (root : originalLobattoClockD γ=0)
    (there : originalLobattoClockD ξ=0) (noncommon : Q.eval ξ≠0)
    (pd : p.degree<(r:WithBot ℕ))
    (deflated : ((X:K[X])-C γ)*p= -(C ((132:K)^3)*Q))
    (atCommon : blockMatch (nodes A) ((cardinalInput γ).eval γ • (1:Fin 18→K)+p.eval γ • w)
      (sharpRawAnchoredBalanced A b) γ inputStop.val) :
    blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) ξ outputStop.val := by
  have bound := actual_delayed_original_block_relation core late rel ξ
  rw [there,mul_zero,zero_smul,zero_sub,←neg_smul] at bound
  have hidden := (blockMatch_nonzero_smul_read (neg_ne_zero.mpr noncommon)).mp bound
  obtain ⟨R,_,reads⟩ := actual_common_cardinal_paid_read strict ho f6 allRaw le step late line
    pure head core rel root pd deflated atCommon
  have result := blockMatch_add_read (reads ξ) (blockMatch_smul_read (R.eval ξ) hidden)
  rw [sub_add_cancel] at result
  exact (blockMatch_nonzero_smul_read (cardinal_input_primitive_nonzero γ ξ root there)).mp result

#print axioms actual_common_cardinal_keeps_noncommon_model_constant_clear
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
