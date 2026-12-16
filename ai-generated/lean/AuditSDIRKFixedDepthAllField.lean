module

public import RKCert.ReviewedNative.SDIRKFixedDepthAllField

public section

open RKResearch.Certified.SDIRKReusableCohorts
open scoped Matrix

#check @exists_paidDiagonalOneTwoSeed
#check @fixedDepthLeadingScale
#check @exists_paidExactSDIRK_leading
#check @le_fixedDepthLeadingScale_of_pow
#print axioms exists_paidDiagonalOneTwoSeed
#print axioms fixedDepthLeadingScale
#print axioms exists_paidExactSDIRK_leading
#print axioms le_fixedDepthLeadingScale_of_pow

/-- The large even terminal needs no finite-field cardinality or
infinitude premise beyond the target factorial payment. -/
example {K : Type*} [Field K] (paid : ((20736 : ℕ).factorial : K)≠0) :
    ∃ (s : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K),
      8*fixedDepthLeadingScale 20736*s≤(fixedDepthLeadingScale 20736+512)*(20736*20736) ∧
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ RKResearch.HasOrder 20736 A b ∧
        ¬RKResearch.HasOrder 20737 A b :=
  exists_paidExactSDIRK_leading 20736 (by decide) paid
