module

public import SDIRKSevenVisibleMixed
public import SDIRKSevenRepeatCompiled
public import SDIRKSevenConcreteMixedCompiled

@[expose] public section

/-! # Optional original-tableau corollaries with explicitly compiled arithmetic -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.MixedResidue

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem no_actual_ZA_repeat
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : A 2 1=0) (hr : rearNearTap γ A b≠0)
    (repeated : ¬Function.Injective (literalModelClock false γ⁻¹ A)) : False :=
  no_actual_ZA_repeat_of_literal_replay repeatCompiledReceipt ho ha hd hγ vis hf hr repeated

theorem no_actual_AZ_repeat
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0)
    (repeated : ¬Function.Injective (literalModelClock true γ⁻¹ A)) : False :=
  no_actual_AZ_repeat_of_literal_replay repeatCompiledReceipt ho ha hd hγ vis hf hr repeated

theorem no_actual_ZA_visible_mixed
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : A 2 1=0) (hr : rearNearTap γ A b≠0) : False :=
  no_actual_ZA_mixed_of_literal_replays compiledLiteralReceipt repeatCompiledReceipt ho ha hd hγ vis hf hr

theorem no_actual_AZ_visible_mixed
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0) : False :=
  no_actual_AZ_mixed_of_literal_replays compiledLiteralReceipt repeatCompiledReceipt ho ha hd hγ vis hf hr

#print axioms no_actual_ZA_repeat
#print axioms no_actual_AZ_repeat
#print axioms no_actual_ZA_visible_mixed
#print axioms no_actual_AZ_visible_mixed

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
