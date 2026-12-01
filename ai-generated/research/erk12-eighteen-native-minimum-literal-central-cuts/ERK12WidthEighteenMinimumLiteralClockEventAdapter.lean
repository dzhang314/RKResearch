module
public import ERK12WidthEighteenMinimumFreeNoFixedResidual
public import ERKNativeCommonTwoEventClock

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}
variable {t : Fin 18} {U : Submodule ℝ (Fin 18→ℝ)}
variable {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]} {J : Finset ℝ} {z : ℝ→ℝ}

/-- The generic two-clock event machine receives the literal
first ties proved on the original minimum tableau. -/
theorem minimum_literal_ties_as_common_first_ties
    (ties : ∀ a∈J,Nonempty (MinimumCommonLiteralTie M w Q a (z a))) :
    ActualCommonFirstTies (nodes A) U J w z := by
  intro a aj
  obtain ⟨T⟩ := ties a aj
  have before := ((minimum_eight_prefix_rows_actual M).2 T.row T.exterior).1
  have after : T.row.val+1≤12 := by omega
  refine ⟨T.row,T.scalarFirst,(T.headMatches _ before.le).mpr le_rfl,?_,?_⟩
  · intro seen
    have t := (T.headMatches _ after).mp seen
    omega
  · apply (T.residualMatches _ after).mpr
    rintro ⟨i,_,early,late,_⟩
    have lt : T.row.val < i.val := late
    omega

/-- Exact original cut-by-cut equality with both generic clock block
event sets. The test deliberately includes the physical origin
separately from a numeric-zero exterior peer. -/
theorem actual_minimum_literal_clock_event_sets
    (strict : ∀ i j,i≤j→A i j=0)
    (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (common : ∀ x : ℝ,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    (ties : ∀ a∈J,Nonempty (MinimumCommonLiteralTie M w Q a (z a)))
    {n : ℕ} (room : n≤12) :
    clockBlockEventSet (nodes A) U (commonOpeningFeature J w) n =
      minimumLiteralOpeningLabels M J n ∧
    clockBlockEventSet (nodes A) U (commonResidualFeature J w z (minimumCoprimeNumeratorFeature Q w)) n =
      minimumLiteralResidualLabels M J n := by
  constructor
  · ext a
    rw [mem_common_opening_event]
    by_cases aj : a∈J
    · obtain ⟨T⟩ := ties a aj
      rw [show (a∈J ∧ ¬blockMatch (nodes A) w U a n) ↔
        ¬blockMatch (nodes A) w U a n from and_iff_right aj]
      exact (minimum_literal_common_event_tests aj T room).1.symm
    · refine ⟨fun h=>(aj h.1).elim,fun h=>?_⟩
      change a∈(minimumExteriorRowsBefore M n).image (nodes A)∩J at h
      exact (aj (Finset.mem_inter.mp h).2).elim
  · ext a
    by_cases aj : a∈J
    · obtain ⟨T⟩ := ties a aj
      rw [mem_common_residual_event aj]
      exact (minimum_literal_common_event_tests aj T room).2.symm
    · rw [mem_ordinary_residual_event aj]
      exact (actual_minimum_literal_ordinary_event_test strict last prot w4 flags zeroLoud
        common aj room).symm

#print axioms minimum_literal_ties_as_common_first_ties
#print axioms actual_minimum_literal_clock_event_sets

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
