module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData1

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open MarkedProjection
variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
theorem check1SPt5 : equalCheck (2^67) (gateAtPoint p1S 5) (.atom (fix10 5 f1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1SPt6 : equalCheck (2^68) (gateAtPoint p1S 6) (.atom (fix10 6 f1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1SPt7 : equalCheck (2^69) (gateAtPoint p1S 7) (.atom (fix10 7 f1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1SPt8 : equalCheck (2^70) (gateAtPoint p1S 8) (.atom (fix10 8 f1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1SPt9 : equalCheck (2^71) (gateAtPoint p1S 9) (.atom (fix10 9 f1))=true := by decide

end RKResearch.Certified.Graded.DepthEight.ShortFace
