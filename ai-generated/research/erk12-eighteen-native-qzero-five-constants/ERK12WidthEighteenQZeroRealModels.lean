module
public import ERK12WidthEighteenQZeroNoMissingModel
public import ERK12RealLobattoFiveGrid

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section

theorem real_original_model_root_finset :
    ∃ M : Finset ℝ,M.card=5 ∧ ∀ a : ℝ,a∈M ↔ originalLobattoClockD a=0 := by
  obtain ⟨z,mono,_,root⟩ := actual_real_lobatto_five_grid
  refine ⟨Finset.univ.image z,?_,fun t=>?_⟩
  · rw [Finset.card_image_of_injective _ mono.injective,Finset.card_univ,Fintype.card_fin]
  · rw [root]
    simp only [Finset.mem_image,Finset.mem_univ,true_and]

/-- All five actual distinct real fixed-model constants are detected
on the original measured prefix of the sharp all-raw Q=0 chart.
No ordering of those five detections is asserted here. -/
theorem actual_real_qzero_all_five_constants
    {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18 → ℝ}
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5≤ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i < cut → i∈Ret.kept) (spill : ActualSharpLateSpill A b cut)
    {η : Fin 18 → ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ ℝ ∙ η)
    {r : ℕ} {w : Fin 18 → ℝ}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (rank : finrank ℝ (sharpRawAnchoredBalanced A b)+r=5)
    {g : Fin 18 → ℝ} {α : ℝ} (core : g∈sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η) :
    ∃ M : Finset ℝ,M.card=5 ∧ (∀ a : ℝ,a∈M ↔ originalLobattoClockD a=0) ∧
      ∀ a∈M,¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) a cut.val := by
  obtain ⟨M,card,model⟩ := real_original_model_root_finset
  exact ⟨M,card,model,fun a ha=>actual_qzero_no_missing_model_constant strict ho f6 allRaw
    Ret C keepEarly spill late line head rank core Qzero M card.le model ((model a).mp ha)⟩

#print axioms real_original_model_root_finset
#print axioms actual_real_qzero_all_five_constants

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
