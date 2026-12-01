module
public import ERK12WidthEighteenMinimumLiteralEventGeometry
public import ERK12WidthEighteenMinimumLiteralResidualShift
public import ERK12NativeAnchoredScalarAdvance

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- With all common clocks begun, the literal residual event
advances the full anchored scalar polynomial flag. Zero model
weights are retained rather than assumed away. -/
theorem actual_minimum_all_begun_residual_flag (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) {i o : Fin 18} (i12 : i.val≤12) (o12 : o.val≤12)
    (step : o.val ≤ i.val+1) {a : ℝ} {s : ℕ}
    (begun : minimumLiteralOpeningLabels M P.shared i.val=P.shared)
    (fresh : a∉minimumLiteralResidualLabels M P.shared i.val)
    (shape : minimumLiteralResidualLabels M P.shared o.val=insert a
      (minimumLiteralResidualLabels M P.shared i.val))
    (same : minimumLiteralOpeningLabels M P.shared o.val=minimumLiteralOpeningLabels M P.shared i.val)
    (budget : (minimumLiteralResidualLabels M P.shared i.val).card+s+P.shared.card=6) :
    let Z := minimumResidualWeight P i.val
    ∀ p : ℝ[X],p.natDegree≤s → ∃ T : ℝ[X],T.natDegree≤s ∧
      ∀ x∈P.grid,(primitive (anchoredGridInput P.grid Z p)).eval x=(x-a)*Z x*T.eval x := by
  dsimp only
  let Z := minimumResidualWeight P i.val
  intro p pd
  have ox (x : ℝ) (xm : x∈P.grid) : x≠0 := ne_of_gt (P.interior x xm).1
  let f := anchoredGridInput P.grid Z p
  have read (x : ℝ) (xm : x∈P.grid) : f.eval x=Z x*p.eval x :=
    anchored_grid_input_val _ _ _ xm (ox x xm)
  obtain ⟨T,Td,paid⟩ := actual_minimum_literal_residual_shift P strict last prot Head w4 flags
    zeroLoud qDegree i12 o12 step fresh shape same budget f p
    (anchored_grid_input_degree _ P.five _ _) (anchored_grid_input_zero _ _ _) pd
    (fun x xm _=>read x xm)
  refine ⟨T,Td,fun x xm=>paid x xm ?_⟩
  rw [begun,Finset.sdiff_self]
  exact Finset.notMem_empty _

/-- The sixth original event after an all-begun center is residual:
no additional genuine common opening is available. -/
theorem actual_minimum_zero_free_next_residual (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (C : MinimumLiteralCentralCuts M P.shared) :
    let J := P.shared
    let B := minimumLiteralResidualLabels M J
    let O := minimumLiteralOpeningLabels M J
    O C.j.val=J →
    nodes A C.j∉B C.j.val ∧ B C.p.val=insert (nodes A C.j) (B C.j.val) ∧ O C.p.val=O C.j.val := by
  dsimp only
  let J := P.shared
  let O := minimumLiteralOpeningLabels M J
  let B := minimumLiteralResidualLabels M J
  intro begun
  change O C.j.val=J at begun
  have pre := C.middleCount
  have aft := C.afterCount
  change (O C.j.val).card+(B C.j.val).card=5 at pre
  change (O C.p.val).card+(B C.p.val).card=6 at aft
  have gain : (O C.j.val).card+(B C.j.val).card<(O C.p.val).card+(B C.p.val).card := by
    rw [pre,aft]
    decide
  have choices := actual_minimum_literal_event_step strict last prot w4 flags zeroLoud P.sharedRoots
    P.ties C.p12 C.secondStep gain
  change (nodes A C.j∉O C.j.val ∧ O C.p.val=insert (nodes A C.j) (O C.j.val) ∧ B C.p.val=B C.j.val) ∨
    (nodes A C.j∉B C.j.val ∧ B C.p.val=insert (nodes A C.j) (B C.j.val) ∧ O C.p.val=O C.j.val)
    at choices
  rcases choices with ⟨fresh,shape,_⟩|residual
  · have entered : nodes A C.j∈O C.p.val := by rw [shape]; exact Finset.mem_insert_self _ _
    have inJ := minimum_literal_opening_subset M J C.p.val entered
    exact (fresh (begun.symm ▸ inJ)).elim
  · exact residual

#print axioms actual_minimum_all_begun_residual_flag
#print axioms actual_minimum_zero_free_next_residual

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
