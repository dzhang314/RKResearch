module

public import RKCert.ReviewedNative.SDIRK8ShortFaceData1

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open MarkedProjection
variable {K : Type*} [Field K]

set_option maxHeartbeats 1000000 in
theorem check1SPt0 : equalCheck (2^51) (gateAtPoint p1S 0) (.atom (fix10 0 f1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1SPt1 : equalCheck (2^54) (gateAtPoint p1S 1) (.atom (fix10 1 f1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1SPt2 : equalCheck (2^59) (gateAtPoint p1S 2) (.atom (fix10 2 f1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1SPt3 : equalCheck (2^63) (gateAtPoint p1S 3) (.atom (fix10 3 f1))=true := by decide

set_option maxHeartbeats 1000000 in
theorem check1SPt4 : equalCheck (2^65) (gateAtPoint p1S 4) (.atom (fix10 4 f1))=true := by decide

end RKResearch.Certified.Graded.DepthEight.ShortFace
