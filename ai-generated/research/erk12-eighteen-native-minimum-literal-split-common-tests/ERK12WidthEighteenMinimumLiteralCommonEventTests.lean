module
public import ERK12WidthEighteenMinimumLiteralSplitCount
public import ERK12WidthEighteenMinimumCommonBeforeFixedLiving

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}
variable {t : Fin 18} {U : Submodule ℝ (Fin 18→ℝ)}
variable {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]} {a z : ℝ} {J : Finset ℝ} {n : ℕ}

/-- A literal common label is present exactly once its earliest
actual exterior row is reached. -/
theorem minimum_literal_common_opening_at
    (aJ : a∈J) (tie : MinimumCommonLiteralTie M w Q a z) :
    a∈minimumLiteralOpeningLabels M J n ↔ tie.row.val<n := by
  rw [show minimumLiteralOpeningLabels M J n=
    (minimumExteriorRowsBefore M n).image (nodes A) ∩ J from rfl]
  constructor
  · intro h
    obtain ⟨j,pre,own⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h).1
    obtain ⟨jR,early⟩ := minimum_mem_exterior_rows_before.mp pre
    have prior : tie.row ≤ j := le_of_not_gt (fun wrong=>
      tie.first j wrong ((minimum_eight_prefix_rows_actual M).2 j jR).2.2 own)
    exact (show tie.row.val ≤ j.val from prior).trans_lt early
  · intro early
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
      ⟨tie.row,minimum_mem_exterior_rows_before.mpr ⟨tie.exterior,early⟩,tie.own⟩,aJ⟩

/-- The completing physical row is strictly later than the paid
raw opening; this remains true after restricting the original cut. -/
theorem minimum_literal_completion_after_common_opening
    (tie : MinimumCommonLiteralTie M w Q a z)
    {j : Fin 18} (jC : j∈completionRows (minimumExteriorRowsBefore M n) (nodes A))
    (own : nodes A j=a) :
    tie.row < j := by
  obtain ⟨_,k,kR,kj,eq⟩ := mem_completion_rows.mp jC
  have before : tie.row ≤ k := le_of_not_gt (fun wrong=>tie.first k wrong
    ((minimum_eight_prefix_rows_actual M).2 k (minimum_mem_exterior_rows_before.mp kR).1).2.2
    (eq.trans own))
  exact before.trans_lt kj

/-- Residual on a common fibre is detected exactly at its later
original living row, not at the opening row. -/
theorem minimum_literal_common_residual_at
    (aJ : a∈J) (tie : MinimumCommonLiteralTie M w Q a z) :
    a∈minimumLiteralResidualLabels M J n ↔
      ∃ j∈minimumEightPrefixRows M,j.val<n ∧ tie.row < j ∧ nodes A j=a := by
  rw [show minimumLiteralResidualLabels M J n=
    ((minimumExteriorRowsBefore M n).image (nodes A) \ J) ∪
    (completionRows (minimumExteriorRowsBefore M n) (nodes A)).image (nodes A) from rfl]
  constructor
  · intro got
    rcases Finset.mem_union.mp got with ordinary|doneC
    · exact ((Finset.mem_sdiff.mp ordinary).2 aJ).elim
    · obtain ⟨j,jC,own⟩ := Finset.mem_image.mp doneC
      obtain ⟨jR,jEarly⟩ := minimum_mem_exterior_rows_before.mp (mem_completion_rows.mp jC).1
      exact ⟨j,jR,jEarly,minimum_literal_completion_after_common_opening tie jC own,own⟩
  · rintro ⟨j,jR,jEarly,ij,ja⟩
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_image.mpr
    refine ⟨j,mem_completion_rows.mpr ⟨minimum_mem_exterior_rows_before.mpr ⟨jR,jEarly⟩,
      tie.row,?_⟩,ja⟩
    refine ⟨minimum_mem_exterior_rows_before.mpr
      ⟨tie.exterior,(show tie.row.val < j.val from ij).trans jEarly⟩,ij,tie.own.trans ja.symm⟩

/-- Tested opening and calibrated residual match the two literal
event sets on every available original cut. -/
theorem minimum_literal_common_event_tests
    (aJ : a∈J) (tie : MinimumCommonLiteralTie M w Q a z) (cut : n≤12) :
    (a∈minimumLiteralOpeningLabels M J n ↔ ¬blockMatch (nodes A) w U a n) ∧
      (a∈minimumLiteralResidualLabels M J n ↔ ¬blockMatch (nodes A) (1-z•w) U a n) := by
  constructor
  · rw [minimum_literal_common_opening_at aJ tie,tie.headMatches n cut,not_le]
  · rw [minimum_literal_common_residual_at aJ tie,tie.residualMatches n cut,not_not]

#print axioms minimum_literal_common_event_tests

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
