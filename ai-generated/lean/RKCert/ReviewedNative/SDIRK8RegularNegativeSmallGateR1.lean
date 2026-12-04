module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataR1
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataQ1sigma
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataJ2

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker BivariateResidue NativePencilProjection
open RegularClock.FrontClock.Split337

set_option exponentiation.threshold 640 in
set_option maxRecDepth 8192 in
theorem small_checked_r1 : packedProduct 567 (2^32) regularNegMods resQ1sigma resJ2 resr1 witr1=true := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
