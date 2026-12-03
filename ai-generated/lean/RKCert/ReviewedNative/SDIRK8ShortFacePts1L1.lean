module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData1

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open MarkedProjection
variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
theorem check1LPt5 : equalCheck (2^80) (gateAtPoint p1L 5) (.atom (fix10 5 h1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1LPt6 : equalCheck (2^83) (gateAtPoint p1L 6) (.atom (fix10 6 h1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1LPt7 : equalCheck (2^85) (gateAtPoint p1L 7) (.atom (fix10 7 h1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1LPt8 : equalCheck (2^87) (gateAtPoint p1L 8) (.atom (fix10 8 h1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1LPt9 : equalCheck (2^89) (gateAtPoint p1L 9) (.atom (fix10 9 h1))=true := by decide

end RKResearch.Certified.Graded.DepthEight.ShortFace
