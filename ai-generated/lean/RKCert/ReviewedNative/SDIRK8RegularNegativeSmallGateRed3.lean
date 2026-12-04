module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataRed3
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataQ3
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataSigma3

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option exponentiation.threshold 640 in
set_option maxRecDepth 8192 in
theorem small_checked_red3 : packedProduct 567 (2^32) regularNegMods resQ3 ressigma3 resred3 witred3=true := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
