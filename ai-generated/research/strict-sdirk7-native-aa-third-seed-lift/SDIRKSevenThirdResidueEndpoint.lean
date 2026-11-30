module
public import SDIRKSevenThirdResidueLift
public import SDIRKSevenAAKappaEndpoint

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]

/-- All four seed reads are earned. Only physical all-live,
A/A near taps and nonexceptional first strides remain. -/
theorem actual_all_live_AA_no_order_of_nonexceptional_replays
    (s : AAJointSReplays) (t : AAWholeFiberReplays)
    (p : thirdPrimaryPassed=true) (r : thirdResiduePassed=true)
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) : False := by
  obtain ⟨f2,r5⟩ := actual_all_live_AA_third_seed_guards p r ho ha hd hγ hb hf hr
  exact actual_all_live_AA_no_order_of_third_reads s t ho ha hd hγ hb hf hr f2 r5 u1 u2 v1 v2

#print axioms actual_all_live_AA_no_order_of_nonexceptional_replays
end RKResearch.Certified.MixedResidue.AAFour
end
