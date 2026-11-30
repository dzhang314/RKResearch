module
public import ERK12WidthEighteenQZeroRealModels
public import ERK12WidthEighteenQZeroAffineContact

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix
noncomputable section

/-- Real original sharp all-raw zero-numerator branch with
head length one. No assumed model-clock visibility remains.
The conclusion does not include other head lengths, nonzero
terminal numerators, or the non-all-raw alternative. -/
theorem actual_real_qzero_rank_one_false
    {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i∈Ret.kept) (spill : ActualSharpLateSpill A b cut)
    {η : Fin 18 → ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ ℝ ∙ η)
    {w : Fin 18 → ℝ}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 2)
    (rank : finrank ℝ (sharpRawAnchoredBalanced A b)+1=5)
    {g : Fin 18 → ℝ} {α : ℝ} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η) :
    False := by
  obtain ⟨M,five,root,seen⟩ := actual_real_qzero_all_five_constants (r:=1) strict ho f6
    allRaw Ret C keepEarly spill late line head rank core Qzero
  exact actual_qzero_rank_one_affine_after_all_five_false strict ho f6 allRaw cut late line
    head core Qzero M five (fun x hx=>(root x).mp hx) seen

#print axioms actual_real_qzero_rank_one_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
