module
public import SDIRKSevenThirdResidueEndpoint
public import SDIRKSevenThirdSpectralLeaf
public import SDIRKSevenThirdResidueLeaf
public import SDIRKSevenAACompleteReplayCompiled

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]

theorem actual_all_live_AA_third_seed_guards_compiled
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0) :
    seed γ⁻¹ A 2≠0 ∧ seed γ⁻¹ A 5≠0 :=
  actual_all_live_AA_third_seed_guards thirdPrimaryCompiled thirdResidueCompiled ho ha hd hγ hb hf hr

theorem actual_all_live_AA_no_order_compiled_of_nonexceptional
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) : False :=
  actual_all_live_AA_no_order_of_nonexceptional_replays aaJointSReplays_compiled aaWholeFiberReplays_compiled
    thirdPrimaryCompiled thirdResidueCompiled ho ha hd hγ hb hf hr u1 u2 v1 v2

#print axioms actual_all_live_AA_third_seed_guards_compiled
#print axioms actual_all_live_AA_no_order_compiled_of_nonexceptional
end RKResearch.Certified.MixedResidue.AAFour
end
