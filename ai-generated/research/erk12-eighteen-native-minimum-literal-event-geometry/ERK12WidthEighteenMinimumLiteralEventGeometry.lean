module
public import ERK12WidthEighteenMinimumLiteralCentralCuts

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]} {J : Finset ℝ} {z : ℝ→ℝ}

theorem minimum_literal_opening_subset (M : MinimumThreeUnitPlacedMasks A b t U)
    (J : Finset ℝ) (n : ℕ) :
    minimumLiteralOpeningLabels M J n⊆J := by
  intro a seen
  change a∈(minimumExteriorRowsBefore M n).image (nodes A)∩J at seen
  exact (Finset.mem_inter.mp seen).2

/-- Exact monotone original event sets through the physical bound. -/
theorem actual_minimum_literal_event_sets_mono
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (common : ∀ x : ℝ,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    (ties : ∀ a∈J,Nonempty (MinimumCommonLiteralTie M w Q a (z a)))
    {n m : ℕ} (le : n ≤ m) (room : m≤12) :
    minimumLiteralOpeningLabels M J n⊆minimumLiteralOpeningLabels M J m ∧
      minimumLiteralResidualLabels M J n⊆minimumLiteralResidualLabels M J m := by
  have en := actual_minimum_literal_clock_event_sets strict last prot w4 flags zeroLoud
    common ties (le.trans room)
  have em := actual_minimum_literal_clock_event_sets strict last prot w4 flags zeroLoud common ties room
  rw [←en.1,←em.1,←en.2,←em.2]
  exact ⟨clock_block_event_set_mono (nodes A) U _ le,clock_block_event_set_mono (nodes A) U _ le⟩

/-- One actual event either inserts the original clock in the opening
set or inserts it in the residual set, never both. -/
theorem actual_minimum_literal_event_step
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (common : ∀ x : ℝ,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    (ties : ∀ a∈J,Nonempty (MinimumCommonLiteralTie M w Q a (z a)))
    {i o : Fin 18} (room : o.val≤12) (step : o.val=i.val+1) :
    let O := minimumLiteralOpeningLabels M J
    let B := minimumLiteralResidualLabels M J
    (O i.val).card+(B i.val).card<(O o.val).card+(B o.val).card →
    (nodes A i∉O i.val ∧ O o.val=insert (nodes A i) (O i.val) ∧ B o.val=B i.val) ∨
      (nodes A i∉B i.val ∧ B o.val=insert (nodes A i) (B i.val) ∧ O o.val=O i.val) := by
  dsimp only
  let c := nodes A
  let v := commonOpeningFeature J w
  let s := commonResidualFeature J w z (minimumCoprimeNumeratorFeature Q w)
  let O := clockBlockEventSet c U v
  let B := clockBlockEventSet c U s
  intro gains
  have basic := minimum_literal_ties_as_common_first_ties ties
  have single := common_two_clock_events_no_double_jump basic (minimumCoprimeNumeratorFeature Q w) i
  have old : i.val≤12 := by omega
  have next : i.val+1≤12 := by omega
  have alias0 := actual_minimum_literal_clock_event_sets strict last prot w4 flags zeroLoud
    common ties old
  have alias1 := actual_minimum_literal_clock_event_sets strict last prot w4 flags zeroLoud
    common ties next
  have grow : (O i.val).card+(B i.val).card<(O (i.val+1)).card+(B (i.val+1)).card := by
    dsimp only [O,B,c,v,s]
    rw [alias0.1,alias0.2,alias1.1,alias1.2,←step]
    exact gains
  have opts := two_clock_event_literal_step_cases (c:=c) (U:=U) (v:=v) (w:=s) i single grow
  dsimp only [c,v,s] at opts
  rw [alias0.1,alias0.2,alias1.1,alias1.2,←step] at opts
  exact opts

#print axioms actual_minimum_literal_event_sets_mono
#print axioms actual_minimum_literal_event_step

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
