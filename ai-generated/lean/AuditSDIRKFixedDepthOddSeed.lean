module

public import RKCert.ReviewedNative.SDIRKFixedDepthOddSeed

public section

open RKResearch.Certified.SDIRKReusableCohorts

#check @fixedDepthOddSeedWidth
#check @exists_paidFixedDepthOddSeed_on_box
#check @fixedDepthRunWidth_entry_scaled
#check @fixedDepthOddSeedWidth_le_scaled
#check @fixedDepthOddExtendedWidth
#check @exists_paidFixedDepthOddExtension
#check @fixedDepthOddExtendedWidth_le_scaled
#print axioms fixedDepthOddSeedWidth
#print axioms exists_paidFixedDepthOddSeed_on_box
#print axioms fixedDepthRunWidth_entry_scaled
#print axioms fixedDepthOddSeedWidth_le_scaled
#print axioms fixedDepthOddExtendedWidth
#print axioms exists_paidFixedDepthOddExtension
#print axioms fixedDepthOddExtendedWidth_le_scaled

open scoped Matrix

/-- An actual odd order after both the fixed-depth prefix and all
specified selective lifts, with no field-size premise. -/
example {K : Type*} [Field K] (paid : ((1201 : ℕ).factorial : K)≠0) :
    ∃ (A : Matrix (Fin (fixedDepthOddExtendedWidth 10 300))
          (Fin (fixedDepthOddExtendedWidth 10 300)) K)
      (b : Fin (fixedDepthOddExtendedWidth 10 300) → K),
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ RKResearch.HasOrder 1201 A b ∧ ¬RKResearch.HasOrder 1202 A b :=
  exists_paidFixedDepthOddExtension 10 300 (by decide) (by decide) (by decide) paid
