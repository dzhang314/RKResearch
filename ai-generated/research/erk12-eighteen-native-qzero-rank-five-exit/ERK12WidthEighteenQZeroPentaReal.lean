module
public import ERK12WidthEighteenQZeroPentaCompletionExit
public import ERK12WidthEighteenQZeroPentaCensus
public import ERK12WidthEighteenQZeroRealModels

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section

/-- Real actual sharp all-raw zero-head branch of length five.
The actual 12-prefix rows, five ordered model pairs and first
two completions are derived rather than assumed. This theorem
retains the genuine original measured frame and Q=0 chart
selection; it is not a general width-eighteen exclusion. -/
theorem actual_real_qzero_rank_five_false
    {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i∈Ret.kept)
    {η : Fin 18 → ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ ℝ ∙ η)
    {w : Fin 18 → ℝ}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 5)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 6)
    (rank : finrank ℝ (sharpRawAnchoredBalanced A b)+5=5)
    {g : Fin 18 → ℝ} {α : ℝ} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η) :
    False := by
  obtain ⟨M,five,root⟩ := real_original_model_root_finset
  obtain ⟨G,_,cover,two⟩ := actual_qzero_penta_prefix_exact_two_each strict ho f6 allRaw Ret C
    keepEarly late line head rank core Qzero M five root
  obtain ⟨pairs⟩ := sharp_penta_pairs_of_two_rows
    (fun a ha=>two a (Finset.mem_insert_of_mem ha))
  exact actual_qzero_penta_two_completions_false strict ho f6 allRaw late line pure head G core
    Qzero five (fun a ha=>(root a).mp ha) cover pairs

#print axioms actual_real_qzero_rank_five_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
