module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataQ1sigma
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataQ1
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataSigma

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option exponentiation.threshold 640 in
set_option maxRecDepth 8192 in
theorem small_checked_Q1sigma : packedProduct 567 (2^32) regularNegMods resQ1 ressigma resQ1sigma witQ1sigma=true := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
