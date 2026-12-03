module

public import RKCert.ReviewedNative.SDIRK8MarkSecL4Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL4Pt0 : equalCheck (2^60) (gateAt .late 4 0) (.atom (fix10 0 pL4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL4Pt1 : equalCheck (2^63) (gateAt .late 4 1) (.atom (fix10 1 pL4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL4Pt2 : equalCheck (2^74) (gateAt .late 4 2) (.atom (fix10 2 pL4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL4Pt3 : equalCheck (2^82) (gateAt .late 4 3) (.atom (fix10 3 pL4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL4Pt4 : equalCheck (2^86) (gateAt .late 4 4) (.atom (fix10 4 pL4))=true := by decide

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
