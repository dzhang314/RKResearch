module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactRootData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay NativePencilProjection

set_option maxRecDepth 8192 in
theorem regular_neg_leading_check :
    regularNegFibre.leadCheck 17 (evenColumns.getD 5 [])=true := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
