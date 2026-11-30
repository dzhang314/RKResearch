module
public import SDIRKSevenAAAllFiberReplays
public import SDIRKSevenAALocalHornerSmallLeaf
public import SDIRKSevenAAFastMediumWholeLeaf
public import SDIRKSevenAABanksCubicLowLeaf
public import SDIRKSevenAALocalFastWhole14Leaf
public import SDIRKSevenAALocalFastWhole15Leaf
public import SDIRKSevenAALocalFastWhole16Leaf
public import SDIRKSevenAALocalFastCubic7Leaf
public import SDIRKSevenAALocalFastCubic8Leaf
public import SDIRKSevenAALocalFastCubic9Leaf
public import SDIRKSevenAALocalFastCubic10Leaf
public import SDIRKSevenAALocalFastCubic11Leaf
public import SDIRKSevenAALocalFastCubic12Leaf
public import SDIRKSevenAALocalFastCubic13Leaf
public import SDIRKSevenAALocalFastCubic14Leaf
public import SDIRKSevenAALocalFastCubic15Leaf
public import SDIRKSevenAALocalFastCubic16Leaf

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.Graded.SDIRKSeven.Border
open scoped Matrix

/-- Optional finite checks. All use isolated stock compiler leaves,
not a compiler invocation over the theorem about methods. -/
theorem aaWholeFiberReplays_compiled : AAWholeFiberReplays :=
  ⟨wholeZSmall_compiled,wholeMedFast_compiled,fastWhole14_compiled,fastWhole15_compiled,
    fastWhole16_compiled,cubicBanksLow_compiled,fastCubic7_compiled,fastCubic8_compiled,fastCubic9_compiled,fastCubic10_compiled,fastCubic11_compiled,fastCubic12_compiled,fastCubic13_compiled,fastCubic14_compiled,fastCubic15_compiled,fastCubic16_compiled⟩

variable {K : Type} [Field K] [CharZero K]

theorem actual_guarded_AA_no_order_of_compiled_fibers (s : AAJointSReplays)
    {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) : False :=
  actual_guarded_AA_no_order_of_all_fiber_replays s aaWholeFiberReplays_compiled
    ho ha hd hγ vis hb hf hr f1 f2 r6 r5 u1 u2 v1 v2

#print axioms aaWholeFiberReplays_compiled
#print axioms actual_guarded_AA_no_order_of_compiled_fibers

end RKResearch.Certified.MixedResidue.AAFour
end
