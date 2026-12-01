module
public import ERK12WidthEighteenMinimumNormalizedCommonBlocks

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- Exact original normalized mixed input: residual labels root the
numerator; every fixed scalar not at a free common axis is paid by
its literal calibrated weight. No tail tableau is introduced. -/
theorem actual_minimum_normalized_mixed_iff (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0)
    (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (F p : ℝ[X]) {n : ℕ} (room : n≤12) :
    (∀ a : ℝ,blockMatch (nodes A) (evalNodes A ((X:ℝ[X])*F)+weightedEval (nodes A) w p) U a n) ↔
      (∀ a∈minimumLiteralResidualLabels M P.shared n,(minimumNormalizedNumerator P F p).eval a=0) ∧
      ∀ a∈P.grid,a∉P.shared \ minimumLiteralOpeningLabels M P.shared n →
        ((X:ℝ[X])*F).eval a=minimumCommonCalibratedWeight P a*(minimumNormalizedNumerator P F p).eval a := by
  let O := minimumLiteralOpeningLabels M P.shared n
  let B := minimumLiteralResidualLabels M P.shared n
  let f := (X:ℝ[X])*F
  let N := minimumNormalizedNumerator P F p
  let input := evalNodes A f+weightedEval (nodes A) w p
  change (∀ a : ℝ,blockMatch (nodes A) input U a n) ↔
    (∀ a∈B,N.eval a=0) ∧ ∀ a∈P.grid,a∉P.shared \ O → f.eval a=minimumCommonCalibratedWeight P a*N.eval a
  have common (a : ℝ) (aj : a∈P.shared) :=
    actual_minimum_normalized_common_block P strict last prot F p room aj
  have ordinary (a : ℝ) (aj : a∉P.shared) :=
    actual_minimum_normalized_ordinary_block P strict last prot w4 flags zeroLoud F p room aj
  constructor
  · intro reads
    refine ⟨fun a ab=>?_,fun a am active=>?_⟩
    · by_cases aj : a∈P.shared
      · exact ((common a aj).mp (reads a)).1 ab
      · exact (ordinary a aj).mp (reads a) ab
    · by_cases aj : a∈P.shared
      · have ao : a∈O := not_not.mp (fun absent=>active (Finset.mem_sdiff.mpr ⟨aj,absent⟩))
        exact ((common a aj).mp (reads a)).2 ao
      · exact minimum_common_ordinary_fixed_read_eq P am aj F p
  · rintro ⟨zeros,fixed⟩ a
    by_cases aj : a∈P.shared
    · apply (common a aj).mpr
      exact ⟨zeros a,fun ao=>fixed a (P.sharedSubset aj) (fun h=>(Finset.mem_sdiff.mp h).2 ao)⟩
    · exact (ordinary a aj).mpr (zeros a)

#print axioms actual_minimum_normalized_mixed_iff

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
