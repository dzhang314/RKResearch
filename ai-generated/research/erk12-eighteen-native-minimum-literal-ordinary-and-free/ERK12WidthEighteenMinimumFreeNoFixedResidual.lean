module
public import ERK12WidthEighteenMinimumLiteralCommonEventTests
public import ERK12WidthEighteenMinimumLiteralOrdinaryEventTests

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- Any unbegun true common root rules out all residual events at
fixed-model labels on the actual measured prefix, both an ordinary
model label and the second row of any other common fibre. -/
theorem actual_minimum_free_no_fixed_residual
    (strict : ∀ i j,i≤j→A i j=0)
    {t : Fin 18} (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    {Q : ℝ[X]} (rel : MinimumLateUnitRelation A T g w Q)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (J : Finset ℝ) (common : ∀ x : ℝ,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    {z : ℝ→ℝ} (ties : ∀ a∈J,Nonempty (MinimumCommonLiteralTie M w Q a (z a)))
    {n : ℕ} (free : (J \ minimumLiteralOpeningLabels M J n).Nonempty)
    {x : ℝ} (model : originalLobattoClockD x=0) :
    x∉minimumLiteralResidualLabels M J n := by
  obtain ⟨a,af⟩ := free
  obtain ⟨aj,away⟩ := Finset.mem_sdiff.mp af
  obtain ⟨aTie⟩ := ties a aj
  have still : n ≤ aTie.row.val := Nat.le_of_not_gt
    (fun early=>away ((minimum_literal_common_opening_at aj aTie).mpr early))
  have ar := ((common a).mp aj).1
  intro xB
  by_cases xJ : x∈J
  · obtain ⟨xTie⟩ := ties x xJ
    obtain ⟨j,jR,early,after,own⟩ := (minimum_literal_common_residual_at xJ xTie).mp xB
    exact minimum_common_free_excludes_fixed_residual strict prot Head M marker gU rel
      flags ar aTie still jR early (own.symm ▸ model) (Or.inr (xTie.later j jR after own).2)
  · obtain ⟨j,jR,early,own⟩ := (minimum_literal_ordinary_residual_at flags common xJ).mp xB
    have xQ : Q.eval x≠0 := fun e=>xJ ((common x).mpr ⟨model,e⟩)
    exact minimum_common_free_excludes_fixed_residual strict prot Head M marker gU rel
      flags ar aTie still jR early (own.symm ▸ model) (Or.inl (own.symm ▸ xQ))

#print axioms actual_minimum_free_no_fixed_residual

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
