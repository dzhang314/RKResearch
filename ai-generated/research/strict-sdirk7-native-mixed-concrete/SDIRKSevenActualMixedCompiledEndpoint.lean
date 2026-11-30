module

public import SDIRKSevenActualMixedAllDistinct
public import SDIRKSevenConcreteMixedCompiled

@[expose] public section

/-! # Convenience corollaries with the single compiler-backed receipt -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.MixedResidue

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem literalAtomicMixedCertificate : AtomicMixedCertificate K :=
  atomicMixedCertificate_of_literal_replay compiledLiteralReceipt

theorem no_actual_distinct_ZA
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : A 2 1=0) (hr : rearNearTap γ A b≠0)
    (distinct : Function.Injective (literalModelClock false γ⁻¹ A)) : False :=
  no_actual_distinct_ZA_of_literal_replay compiledLiteralReceipt ho ha hd hγ vis hf hr distinct

theorem no_actual_distinct_AZ
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0)
    (distinct : Function.Injective (literalModelClock true γ⁻¹ A)) : False :=
  no_actual_distinct_AZ_of_literal_replay compiledLiteralReceipt ho ha hd hγ vis hf hr distinct

#print axioms no_actual_distinct_ZA
#print axioms no_actual_distinct_AZ

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
