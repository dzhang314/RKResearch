module
public import SDIRKSevenWidthEightDispatch
public import SDIRKSevenCommonDiagonalPad
public import SDIRKSevenRealNineWitness

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.StagePadding

/-- The standard-axiom assembly retaining the full finite replay record. -/
theorem strict_sdirk_order_seven_real_stage_minimum_of_replays (r : WidthEightCompleteReplays) :
    IsLeast {s : ℕ | ∃ (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s→ℝ) (γ : ℝ),
      A.IsLowerTriangular ∧ (∀ i,A i i=γ) ∧ γ≠0 ∧ HasOrder 7 A b} 9 := by
  constructor
  · obtain ⟨A,b,γ,hA,hD,hγ,_,h7,_⟩ := exists_real_strict_sdirk9_order7_exact
    exact ⟨A,b,γ,hA,hD,hγ,h7⟩
  · intro s hs
    obtain ⟨A,b,γ,hA,hD,hγ,h7⟩ := hs
    exact strict_sdirk_stages_gt_of_exact_exclusion
      (fun _ _ _ hp ht hd hg=>no_actual_width_eight_order_seven_of_replays r hp ht hd hg)
      h7 hA hD hγ

#print axioms strict_sdirk_order_seven_real_stage_minimum_of_replays

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
