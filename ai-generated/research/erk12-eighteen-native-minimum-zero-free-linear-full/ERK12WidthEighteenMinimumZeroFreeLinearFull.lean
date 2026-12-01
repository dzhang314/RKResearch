module
public import ERK12WidthEighteenMinimumAllBegunResidualFlag
public import ERK12WidthEighteenMinimumAllResidualFalse
public import ERK12NativeSmallActiveCardinalExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- At the actual all-begun fifth observation, the following affine
primitive flag forces full nonzero support on the fixed real grid.
Empty support is excluded at the literal last fixed loss; nonempty
partial support is excluded by the published linear scalar gate. -/
theorem actual_minimum_zero_free_linear_full (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w Q)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) (C : MinimumLiteralCentralCuts M P.shared)
    (begun : minimumLiteralOpeningLabels M P.shared C.j.val=P.shared) :
    let Z := minimumResidualWeight P C.j.val
    (∀ x∈P.grid,Z x≠0) ∧ Nonempty (AnchoredDerivativeFamily P.grid (nodes A C.j) Z 1) := by
  dsimp only
  let O := minimumLiteralOpeningLabels M P.shared
  let B := minimumLiteralResidualLabels M P.shared
  let Z := minimumResidualWeight P C.j.val
  change O C.j.val=P.shared at begun
  have j12 : C.j.val≤12 := (show C.j.val ≤ C.p.val from C.jp).trans C.p12
  obtain ⟨fresh,shape,same⟩ := actual_minimum_zero_free_next_residual P strict last prot w4 flags
    zeroLoud C begun
  have totals := C.middleCount
  change (O C.j.val).card+(B C.j.val).card=5 at totals
  rw [begun] at totals
  have bud : (B C.j.val).card+1+P.shared.card=6 := by omega
  have pay := actual_minimum_all_begun_residual_flag P strict last prot Head w4 flags zeroLoud qDegree
    j12 C.p12 C.secondStep.le begun fresh shape same bud
  have root (x : ℝ) (xm : x∈P.grid) : originalLobattoClockD x=0 := (P.roots x).mp xm
  have x0 (x : ℝ) (xm : x∈P.grid) : x≠0 := ne_of_gt (P.interior x xm).1
  have full (x : ℝ) (xm : x∈P.grid) : Z x≠0 := by
    intro dead
    by_cases hasSupport : ∃ y∈P.grid,Z y≠0
    · obtain ⟨y,ym,alive⟩ := hasSupport
      exact anchored_linear_partial_support_exit P.grid P.five root x0 Z (nodes A C.j)
        ym alive xm dead pay
    · have all : P.grid⊆B C.j.val := by
        intro a am
        by_contra off
        exact hasSupport ⟨a,am,(minimum_residual_weight_ne_iff P C.j.val am).mpr off⟩
      have ok : (B C.j.val).card+P.shared.card≤7 := by omega
      exact actual_minimum_all_residual_models_false P strict last prot Head w4 marker gU rel
        flags zeroLoud qDegree j12 ok all
  exact ⟨full,anchored_grid_forward_gives_derivative_family P.grid P.five x0 Z (nodes A C.j)
    1 P.grid (fun _ h=>h) (by rw [P.five]; decide) full pay⟩

#print axioms actual_minimum_zero_free_linear_full

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
