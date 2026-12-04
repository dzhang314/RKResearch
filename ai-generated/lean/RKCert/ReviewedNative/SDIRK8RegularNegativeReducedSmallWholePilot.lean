module

public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataInverse
public import RKCert.ReviewedNative.SDIRK8RegularNegativeCompactDataRedtrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay BivariateResidue

set_option exponentiation.threshold 640 in
set_option maxRecDepth 8192 in
/-- Optional comparison on a degree-eight product only; the full
degree-twenty leaf checks use the certified per-column route. -/
theorem checked_reduced_inverse_small_whole :
    packedProduct 567 (2^32) regularNegMods resinverse resredtrace [[1]] witinverse=true := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
