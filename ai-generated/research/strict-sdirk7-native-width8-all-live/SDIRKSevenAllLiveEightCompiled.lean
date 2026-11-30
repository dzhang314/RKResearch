module
public import SDIRKSevenAllLiveEight
public import SDIRKSevenAAOneExceptionalEndpointCompiled
public import SDIRKSevenVisibleMixedCompiled

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.MixedResidue
open RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]

/-- No spacing, near-tap, clock separation, seed or visibility premises.
All eight output weights must still be genuinely nonzero. -/
theorem no_actual_all_live_width_eight
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) : False := by
  refine no_actual_all_live_width_eight_of_replays aaJointSReplays_compiled aaWholeFiberReplays_compiled
    thirdPrimaryCompiled thirdResidueCompiled ?_ ?_ compiledLiteralReceipt repeatCompiledReceipt
      ho ha hd hγ hb
  · intro two
    cases two
    · exact exceptionProj1_exact
    · exact exceptionProj2_exact
  · intro two
    cases two
    · exact exceptionResidue1_exact
    · exact exceptionResidue2_exact

#print axioms no_actual_all_live_width_eight

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
