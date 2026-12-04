module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataRed1
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactReducedConstants
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataR1

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option exponentiation.threshold 640 in
set_option maxRecDepth 8192 in
theorem small_checked_red1 : packedProduct 285 (2^24) regularNegMods resfour resr1 resred1 witred1=true := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
