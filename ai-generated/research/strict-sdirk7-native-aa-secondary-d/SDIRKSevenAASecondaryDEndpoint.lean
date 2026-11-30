module

public import SDIRKSevenAASecondaryDBinding
public import SDIRKSevenAASecondaryDCompiled

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.Graded.SDIRKSeven.Border

variable {K : Type*} [Field K] [CharZero K]

/-- Only the isolated finite coefficient check contributes a compiler axiom. -/
theorem actual_AA_secondaryD_zero {z u v : K} (point : AAAlgebraicPoint z u v) :
    aaSecondaryD z (u+v) (u*v)=0 :=
  actual_AA_secondaryD_zero_of_literal_coefficients secondaryDCompiledReceipt point

#print axioms actual_AA_secondaryD_zero

end RKResearch.Certified.MixedResidue.AAFour
end
