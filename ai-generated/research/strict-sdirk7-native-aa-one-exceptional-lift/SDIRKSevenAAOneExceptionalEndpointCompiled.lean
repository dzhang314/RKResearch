module
public import SDIRKSevenAAOneExceptionalEndpoint
public import SDIRKSevenAAOneExceptionalProjectionLeaf
public import SDIRKSevenAAOneExceptionalResidueLeaf
public import SDIRKSevenThirdResidueEndpointCompiled

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]

/-- Compiler-discharge variant. The only nonstandard axioms are in
fixed exact arithmetic leaves, not in tableau or field reasoning. -/
theorem actual_all_live_AA_no_order_compiled_all_spacings
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0) : False := by
  refine actual_all_live_AA_no_order_of_all_spacing_replays aaJointSReplays_compiled
    aaWholeFiberReplays_compiled thirdPrimaryCompiled thirdResidueCompiled ?_ ?_ ho ha hd hγ hb hf hr
  · intro two
    cases two
    · exact exceptionProj1_exact
    · exact exceptionProj2_exact
  · intro two
    cases two
    · exact exceptionResidue1_exact
    · exact exceptionResidue2_exact

#print axioms actual_all_live_AA_no_order_compiled_all_spacings

end RKResearch.Certified.MixedResidue.AAFour
end
