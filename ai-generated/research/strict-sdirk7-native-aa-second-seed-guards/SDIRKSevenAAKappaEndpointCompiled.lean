module
public import SDIRKSevenAAKappaEndpoint
public import SDIRKSevenAACompleteReplayCompiled

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]

/-- The optional all-live A/A join adds no new finite compiler axiom. -/
theorem actual_all_live_AA_no_order_compiled_of_third_reads
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f2 : seed γ⁻¹ A 2≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) : False :=
  actual_all_live_AA_no_order_of_third_reads aaJointSReplays_compiled aaWholeFiberReplays_compiled
    ho ha hd hγ hb hf hr f2 r5 u1 u2 v1 v2

#print axioms actual_all_live_AA_no_order_compiled_of_third_reads
end RKResearch.Certified.MixedResidue.AAFour
end
