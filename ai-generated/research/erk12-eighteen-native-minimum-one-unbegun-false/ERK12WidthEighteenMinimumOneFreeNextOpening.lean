module
public import ERK12WidthEighteenMinimumOneFreeConstantFalse
public import ERK12WidthEighteenMinimumLiteralEventGeometry

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- At the one-free central cut, the next physical event is the
actual last common opening. In particular its residual hull does not
change. The alternative is the proved original constant residual exit. -/
theorem actual_minimum_one_free_next_opening (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w Q)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) (C : MinimumLiteralCentralCuts M P.shared) {γ : ℝ} :
    let O := minimumLiteralOpeningLabels M P.shared
    let B := minimumLiteralResidualLabels M P.shared
    P.shared \ O C.j.val={γ} →
      nodes A C.j=γ ∧ γ∉O C.j.val ∧
      O C.p.val=insert γ (O C.j.val) ∧ B C.p.val=B C.j.val := by
  dsimp only
  let J := P.shared
  let O := minimumLiteralOpeningLabels M J
  let B := minimumLiteralResidualLabels M J
  intro one
  change J \ O C.j.val={γ} at one
  have j12 : C.j.val≤12 := (show C.j.val ≤ C.p.val from C.jp).trans C.p12
  have now := C.middleCount
  have next := C.afterCount
  change (O C.j.val).card+(B C.j.val).card=5 at now
  change (O C.p.val).card+(B C.p.val).card=6 at next
  have gains : (O C.j.val).card+(B C.j.val).card<(O C.p.val).card+(B C.p.val).card := by
    rw [now,next]
    decide
  have event := actual_minimum_literal_event_step strict last prot w4 flags zeroLoud P.sharedRoots
    P.ties C.p12 C.secondStep gains
  change (nodes A C.j∉O C.j.val ∧ O C.p.val=insert (nodes A C.j) (O C.j.val) ∧ B C.p.val=B C.j.val) ∨
    (nodes A C.j∉B C.j.val ∧ B C.p.val=insert (nodes A C.j) (B C.j.val) ∧ O C.p.val=O C.j.val) at event
  rcases event with ⟨fresh,opening,sameB⟩|⟨fresh,residual,sameO⟩
  · have entered : nodes A C.j∈O C.p.val := by rw [opening]; exact Finset.mem_insert_self _ _
    have xJ := minimum_literal_opening_subset M J C.p.val entered
    have free : nodes A C.j∈J \ O C.j.val := Finset.mem_sdiff.mpr ⟨xJ,fresh⟩
    rw [one,Finset.mem_singleton] at free
    refine ⟨free,?_,?_,sameB⟩
    · rw [←free]
      exact fresh
    · rw [←free]
      exact opening
  · have size := Finset.card_sdiff_of_subset (minimum_literal_opening_subset M J C.j.val)
    have le := Finset.card_le_card (minimum_literal_opening_subset M J C.j.val)
    rw [one,Finset.card_singleton] at size
    change 1=J.card-(O C.j.val).card at size
    change (O C.j.val).card ≤ J.card at le
    have budget : (B C.j.val).card+J.card=6 := by omega
    exact (actual_minimum_one_free_constant_residual_false P strict last prot Head w4
      marker gU rel flags zeroLoud qDegree j12 C.p12 C.secondStep.le one fresh residual sameO budget).elim

#print axioms actual_minimum_one_free_next_opening

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
