module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData2

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open MarkedProjection
variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
theorem check2LPt0 : equalCheck (2^57) (gateAtPoint p2L 0) (.atom (fix10 0 h2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2LPt1 : equalCheck (2^59) (gateAtPoint p2L 1) (.atom (fix10 1 h2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2LPt2 : equalCheck (2^69) (gateAtPoint p2L 2) (.atom (fix10 2 h2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2LPt3 : equalCheck (2^77) (gateAtPoint p2L 3) (.atom (fix10 3 h2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2LPt4 : equalCheck (2^82) (gateAtPoint p2L 4) (.atom (fix10 4 h2))=true := by decide

end RKResearch.Certified.Graded.DepthEight.ShortFace
