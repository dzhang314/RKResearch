module

public import RKCert.ReviewedNative.SDIRK8RegularOtherScaleResidueData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock.KroneckerSource RegularClock.FrontClock.Split337 NativePencilProjection
open BivariateResidue

set_option maxRecDepth 4096 in
theorem odd_scale_modulus_check :
    SmallResidue.reduceCoeffs 17 (IntegerPolyRootReplay.scale oddScaleRootScale oddScaleRootData)=oddScaleModulus := by
  decide

set_option maxRecDepth 4096 in
theorem odd_scale_leading_check : oddScaleFibre.leadCheck 17 (evenColumns.getD 5 [])=true := by
  decide

set_option maxRecDepth 4096 in
theorem odd_scale_carrier_check : oddScaleFibre.carrierCheck 17 evenColumns=true := by
  decide

set_option maxRecDepth 4096 in
theorem odd_scale_G_inverse_check :
    packedProduct 75 (2^112) oddScaleModuli oddScaleGInverse discriminantColumns
      [[1]] oddScaleInverseWitness=true := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
