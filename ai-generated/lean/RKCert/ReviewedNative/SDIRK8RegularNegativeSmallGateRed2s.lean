module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataRed2s
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataQ2
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataSigma2

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option exponentiation.threshold 640 in
set_option maxRecDepth 8192 in
theorem small_checked_red2s : packedProduct 567 (2^32) regularNegMods resQ2 ressigma2 resred2s witred2s=true := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
