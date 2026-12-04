module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataRed2
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactReducedConstants
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataRed2tail

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option exponentiation.threshold 640 in
set_option maxRecDepth 8192 in
theorem small_checked_red2 : packedProduct 285 (2^16) regularNegMods restwo resred2Tail resred2 witred2=true := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
