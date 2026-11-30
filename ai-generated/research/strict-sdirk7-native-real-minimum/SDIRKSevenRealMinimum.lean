module
public import SDIRKSevenNativeStageFloor
public import SDIRKSevenRealMinimumReplay

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.StagePadding

/-- Exact order seven at a prescribed physical width; unqualified real
strict SDIRK, including signed weights. -/
theorem strict_sdirk_order_seven_real_exact_width_iff (s : ℕ) :
    (∃ (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s→ℝ) (γ : ℝ),
      A.IsLowerTriangular ∧ (∀ i,A i i=γ) ∧ γ≠0 ∧ HasOrder 7 A b ∧ ¬ HasOrder 8 A b) ↔
    9≤s := by
  constructor
  · rintro ⟨A,b,γ,hA,hD,hγ,h7,_⟩
    exact strict_sdirk_order_seven_stage_floor h7 hA hD hγ
  · intro hs
    obtain ⟨A,b,γ,hA,hD,hγ,_,h7,h8⟩ := exists_real_strict_sdirk9_order7_exact
    exact ⟨commonDiagonalPad A s γ,zeroPadVec b s,γ,commonDiagonalPad_lower A hs γ hA,
      commonDiagonalPad_diag A γ hD,hγ,(hasOrder_commonDiagonalPad_iff hs γ).2 h7,
      fun hn=>h8 ((hasOrder_commonDiagonalPad_iff hs γ).1 hn)⟩

/-- The unqualified real stage minimum with all finite compiler receipts. -/
theorem strict_sdirk_order_seven_real_stage_minimum :
    IsLeast {s : ℕ | ∃ (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s→ℝ) (γ : ℝ),
      A.IsLowerTriangular ∧ (∀ i,A i i=γ) ∧ γ≠0 ∧ HasOrder 7 A b} 9 := by
  constructor
  · obtain ⟨A,b,γ,hA,hD,hγ,_,h7,_⟩ := exists_real_strict_sdirk9_order7_exact
    exact ⟨A,b,γ,hA,hD,hγ,h7⟩
  · intro s hs
    obtain ⟨A,b,γ,hA,hD,hγ,h7⟩ := hs
    exact strict_sdirk_order_seven_stage_floor h7 hA hD hγ

#print axioms strict_sdirk_order_seven_real_exact_width_iff
#print axioms strict_sdirk_order_seven_real_stage_minimum

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
