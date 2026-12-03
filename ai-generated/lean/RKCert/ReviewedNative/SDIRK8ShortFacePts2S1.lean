module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData2

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open MarkedProjection
variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
theorem check2SPt5 : equalCheck (2^77) (gateAtPoint p2S 5) (.atom (fix10 5 f2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2SPt6 : equalCheck (2^78) (gateAtPoint p2S 6) (.atom (fix10 6 f2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2SPt7 : equalCheck (2^79) (gateAtPoint p2S 7) (.atom (fix10 7 f2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2SPt8 : equalCheck (2^80) (gateAtPoint p2S 8) (.atom (fix10 8 f2))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check2SPt9 : equalCheck (2^81) (gateAtPoint p2S 9) (.atom (fix10 9 f2))=true := by decide

end RKResearch.Certified.Graded.DepthEight.ShortFace
