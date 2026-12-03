module

public import RKCert.ReviewedNative.SDIRK8MarkSecL4Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL4Pt5 : equalCheck (2^90) (gateAt .late 4 5) (.atom (fix10 5 pL4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL4Pt6 : equalCheck (2^92) (gateAt .late 4 6) (.atom (fix10 6 pL4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL4Pt7 : equalCheck (2^95) (gateAt .late 4 7) (.atom (fix10 7 pL4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL4Pt8 : equalCheck (2^96) (gateAt .late 4 8) (.atom (fix10 8 pL4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL4Pt9 : equalCheck (2^98) (gateAt .late 4 9) (.atom (fix10 9 pL4))=true := by decide

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
