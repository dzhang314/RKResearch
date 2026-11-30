module

public import SDIRKSevenAAPrimaryIdentity
public import SDIRKSevenAAPrimaryCoeffCompiled

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.CoefficientResultant
open RKResearch.Certified.Graded.SDIRKSeven.Border

variable {K : Type*} [Field K] [CharZero K]

theorem aa_primary_identity (s z : K) :
    cubicBezoutDet (aaSymQ s z) (aaSymBare s z)=
      (aaProjectionFScale:K)*z^4*aaProjectionF s z :=
  aa_primary_identity_of_literal_coefficients primaryCoeffCompiled s z

theorem actual_AA_primary_horizon {z u v : K} (point : AAAlgebraicPoint z u v) :
    aaProjectionF (u+v) z=0 :=
  actual_AA_primary_horizon_of_literal_coefficients primaryCoeffCompiled point

#print axioms aa_primary_identity
#print axioms actual_AA_primary_horizon

end RKResearch.Certified.MixedResidue.AAFour
end
