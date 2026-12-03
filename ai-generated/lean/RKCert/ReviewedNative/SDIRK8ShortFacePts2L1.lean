module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData2

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open MarkedProjection
variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
theorem check2LPt5 : equalCheck (2^85) (gateAtPoint p2L 5) (.atom (fix10 5 h2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2LPt6 : equalCheck (2^88) (gateAtPoint p2L 6) (.atom (fix10 6 h2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2LPt7 : equalCheck (2^90) (gateAtPoint p2L 7) (.atom (fix10 7 h2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2LPt8 : equalCheck (2^92) (gateAtPoint p2L 8) (.atom (fix10 8 h2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2LPt9 : equalCheck (2^94) (gateAtPoint p2L 9) (.atom (fix10 9 h2))=true := by decide

end RKResearch.Certified.Graded.DepthEight.ShortFace
