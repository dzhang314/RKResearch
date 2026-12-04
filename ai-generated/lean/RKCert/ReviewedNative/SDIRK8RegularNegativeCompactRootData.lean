module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactModuli
public import RKCert.ReviewedNative.SDIRK8RegularOpeningCofactorDataBR
public import RKCert.ReviewedNative.SDIRK8RegularOpeningProjectionModels

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay BivariateResidue NativePencilProjection

def regularNegFibre : FibreInverseData :=
  ⟨regularNegModulus,284,regularNegLeadInverse,regularNegCarrier,[]⟩

set_option exponentiation.threshold 640 in
set_option maxRecDepth 8192 in
theorem regular_neg_modulus_check :
    SmallResidue.reduceCoeffs 17 (IntegerPolyRootReplay.scale regularNegRootScale regularDeflatedR)
      =regularNegModulus := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
