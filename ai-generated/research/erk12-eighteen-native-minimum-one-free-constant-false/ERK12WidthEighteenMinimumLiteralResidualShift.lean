module
public import ERK12WidthEighteenMinimumNormalizedScalarTransition

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- A residual event adds the literal factor X-a and leaves both
the free common set and the residual polynomial exponent unchanged. -/
theorem actual_minimum_literal_residual_shift (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) {i o : Fin 18} (i12 : i.val≤12) (o12 : o.val≤12)
    (step : o.val ≤ i.val+1) {a : ℝ} {s : ℕ}
    (fresh : a∉minimumLiteralResidualLabels M P.shared i.val)
    (shape : minimumLiteralResidualLabels M P.shared o.val=insert a
      (minimumLiteralResidualLabels M P.shared i.val))
    (same : minimumLiteralOpeningLabels M P.shared o.val=minimumLiteralOpeningLabels M P.shared i.val)
    (budget : (minimumLiteralResidualLabels M P.shared i.val).card+s+P.shared.card=6) :
    ∀ f p : ℝ[X],f.natDegree≤5 → f.eval 0=0 → p.natDegree≤s →
      (∀ x∈P.grid,x∉P.shared \ minimumLiteralOpeningLabels M P.shared i.val →
        f.eval x=minimumResidualWeight P i.val x*p.eval x) →
      ∃ T : ℝ[X],T.natDegree≤s ∧
        ∀ x∈P.grid,x∉P.shared \ minimumLiteralOpeningLabels M P.shared i.val →
          (primitive f).eval x=(x-a)*minimumResidualWeight P i.val x*T.eval x := by
  have budgetOut : (minimumLiteralResidualLabels M P.shared o.val).card+s+P.shared.card=7 := by
    rw [shape,Finset.card_insert_of_notMem fresh]
    omega
  intro f p fd f0 pd fits
  obtain ⟨T,Td,reads⟩ := actual_minimum_normalized_scalar_transition P strict last prot Head
    w4 flags zeroLoud qDegree i12 o12 step budget budgetOut f p fd f0 pd fits
  refine ⟨T,Td,fun x xm active=>?_⟩
  have read := reads x xm (by rw [same]; exact active)
  rw [minimum_residual_weight_after_insert P fresh shape] at read
  exact read

/-- If a true common root is free, the literal residual weight has
full support on the five actual fixed labels. This is paid by the
actual first-opening-before-fixed-contact chronology. -/
theorem actual_minimum_free_residual_weight_full {T g : Fin 18→ℝ}
    (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w Q)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    {n : ℕ} (free : (P.shared \ minimumLiteralOpeningLabels M P.shared n).Nonempty) :
    ∀ x∈P.grid,minimumResidualWeight P n x≠0 := by
  intro x xm
  apply (minimum_residual_weight_ne_iff P n xm).mpr
  exact actual_minimum_free_no_fixed_residual strict prot Head M marker gU rel flags P.shared
    P.sharedRoots P.ties free ((P.roots x).mp xm)

#print axioms actual_minimum_literal_residual_shift
#print axioms actual_minimum_free_residual_weight_full

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
