module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactRootData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay BivariateResidue NativePencilProjection

local notation "nm" => SmallResidue.normalize 17 regularNegModulus 284

set_option maxRecDepth 8192 in
theorem regular_neg_carrier_row1 : nm regularNegCarrierc01 =
    nm (IntegerPolyRootReplay.mul regularNegLeadInverse (evenColumns.getD 1 [])) := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
