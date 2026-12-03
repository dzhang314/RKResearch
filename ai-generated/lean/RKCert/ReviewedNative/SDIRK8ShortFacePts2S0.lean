module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData2

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open MarkedProjection
variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
theorem check2SPt0 : equalCheck (2^62) (gateAtPoint p2S 0) (.atom (fix10 0 f2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2SPt1 : equalCheck (2^65) (gateAtPoint p2S 1) (.atom (fix10 1 f2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2SPt2 : equalCheck (2^69) (gateAtPoint p2S 2) (.atom (fix10 2 f2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2SPt3 : equalCheck (2^73) (gateAtPoint p2S 3) (.atom (fix10 3 f2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2SPt4 : equalCheck (2^75) (gateAtPoint p2S 4) (.atom (fix10 4 f2))=true := by decide

end RKResearch.Certified.Graded.DepthEight.ShortFace
