module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData1

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open MarkedProjection
variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
theorem check1LPt0 : equalCheck (2^52) (gateAtPoint p1L 0) (.atom (fix10 0 h1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1LPt1 : equalCheck (2^54) (gateAtPoint p1L 1) (.atom (fix10 1 h1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1LPt2 : equalCheck (2^64) (gateAtPoint p1L 2) (.atom (fix10 2 h1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1LPt3 : equalCheck (2^72) (gateAtPoint p1L 3) (.atom (fix10 3 h1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1LPt4 : equalCheck (2^77) (gateAtPoint p1L 4) (.atom (fix10 4 h1))=true := by decide

end RKResearch.Certified.Graded.DepthEight.ShortFace
