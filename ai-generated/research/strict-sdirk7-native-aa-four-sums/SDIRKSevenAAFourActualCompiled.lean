module

public import SDIRKSevenAAFourActual
public import SDIRKSevenAAFourCompiled

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

/-- Optional endpoint. Its only additional axiom is the explicitly
separated native_decide check of the eight modular inverse products. -/
theorem no_actual_AA_four_sums
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2)
    (hs : aaSmallSum (frontFirstGap γ A+rearFirstGap γ A)) : False :=
  no_actual_AA_four_sums_of_literal_replay fourCompiledReceipt ho ha hd hγ vis hb hf hr
    f1 f2 r6 r5 u1 u2 v1 v2 hs

#print axioms no_actual_AA_four_sums

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
