module
public import SDIRKSevenAAKappaZero
public import SDIRKSevenAAAllFiberReplays

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]

theorem actual_guarded_AA_no_order_of_third_reads
    (s : AAJointSReplays) (h : AAWholeFiberReplays)
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f2 : seed γ⁻¹ A 2≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) : False := by
  obtain ⟨f1,r6⟩ := actual_AA_second_seed_guards ho ha hd hγ vis hb hf hr
  exact actual_guarded_AA_no_order_of_all_fiber_replays s h
    ho ha hd hγ vis hb hf hr f1 f2 r6 r5 u1 u2 v1 v2

/-- On the all-live chart visibility is proved, not passed to the
earlier guarded endpoint. -/
theorem actual_all_live_AA_no_order_of_third_reads
    (s : AAJointSReplays) (h : AAWholeFiberReplays)
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f2 : seed γ⁻¹ A 2≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) : False :=
  actual_guarded_AA_no_order_of_third_reads s h ho ha hd hγ
    (actual_visible_of_first_weight ha hd hγ (hb 0)) hb hf hr f2 r5 u1 u2 v1 v2

#print axioms actual_all_live_AA_no_order_of_third_reads
#print axioms actual_guarded_AA_no_order_of_third_reads
end RKResearch.Certified.MixedResidue.AAFour
end
