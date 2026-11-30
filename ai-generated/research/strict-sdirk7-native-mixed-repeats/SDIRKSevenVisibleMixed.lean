module

public import SDIRKSevenActualMixedRepeats
public import SDIRKSevenActualMixedAllDistinct

@[expose] public section

/-! # Complete visible mixed exclusion from the two literal finite receipts -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open RKResearch.Certified.MixedResidue

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- Both exactly complementary physical label cases are discharged.
The zero-weight/zero-seed charts without visibility are not asserted. -/
theorem no_actual_ZA_mixed_of_literal_replays
    (distinctReceipt : allPassed=true) (repeatReceipt : repeatPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : A 2 1=0) (hr : rearNearTap γ A b≠0) : False := by
  by_cases p : Function.Injective (literalModelClock false γ⁻¹ A)
  · exact no_actual_distinct_ZA_of_literal_replay distinctReceipt ho ha hd hγ vis hf hr p
  · exact no_actual_ZA_repeat_of_literal_replay repeatReceipt ho ha hd hγ vis hf hr p

theorem no_actual_AZ_mixed_of_literal_replays
    (distinctReceipt : allPassed=true) (repeatReceipt : repeatPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0) : False := by
  by_cases p : Function.Injective (literalModelClock true γ⁻¹ A)
  · exact no_actual_distinct_AZ_of_literal_replay distinctReceipt ho ha hd hγ vis hf hr p
  · exact no_actual_AZ_repeat_of_literal_replay repeatReceipt ho ha hd hγ vis hf hr p

#print axioms no_actual_ZA_mixed_of_literal_replays
#print axioms no_actual_AZ_mixed_of_literal_replays

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
