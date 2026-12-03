module

public import RKCert.ReviewedNative.SDIRK8MarkSecL3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL3Pt0 : equalCheck (2^55) (gateAt .late 3 0) (.atom (fix10 0 pL3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL3Pt1 : equalCheck (2^58) (gateAt .late 3 1) (.atom (fix10 1 pL3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL3Pt2 : equalCheck (2^69) (gateAt .late 3 2) (.atom (fix10 2 pL3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL3Pt3 : equalCheck (2^77) (gateAt .late 3 3) (.atom (fix10 3 pL3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL3Pt4 : equalCheck (2^82) (gateAt .late 3 4) (.atom (fix10 4 pL3))=true := by decide

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
