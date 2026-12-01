module
public import ERK12WidthEighteenMinimumLiteralMaskPrefixPayment

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module LiveCore RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- On an actual pre-marker cut in the minimum chart, a block match
is exactly zero at the exterior rows of its original clock. This
recovers the tree-independent matching language without any sharp-rank
retention or artificial core deletion premise. -/
theorem actual_minimum_block_match_iff_exterior_zeros
    {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} (M : MinimumThreeUnitPlacedMasks A b t U)
    (g : Fin 18→ℝ) (a : ℝ) {n : ℕ} (room : n≤12) :
    blockMatch (nodes A) g U a n ↔
      ∀ i : Fin 18,i.val < n → ¬live U i → nodes A i=a → g i=0 := by
  constructor
  · rintro ⟨u,uU,reads⟩ i early outside own
    rw [←reads i early own,val_eq_zero_of_not_live outside uU]
  · intro localRead
    let gLocal := blockMask (nodes A) a g
    have vanishes (i : Fin 18) (early : i.val < n) (outside : ¬live U i) : gLocal i=0 := by
      by_cases atA : nodes A i=a
      · simp only [gLocal,blockMask,ite_eq_left atA]
        exact localRead i early outside atA
      · simp only [gLocal,blockMask,ite_eq_right atA]
    obtain ⟨u,uU,paid⟩ := actual_minimum_uniform_literal_prefix_match prot M gLocal room vanishes
    exact ⟨u,uU,fun i early own=>by simpa only [gLocal,blockMask,ite_eq_left own] using paid i early⟩

#print axioms actual_minimum_block_match_iff_exterior_zeros

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
