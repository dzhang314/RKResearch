module

public import RKCert.ReviewedNative.SDIRK8MarkSecL3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL3Pt5 : equalCheck (2^85) (gateAt .late 3 5) (.atom (fix10 5 pL3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL3Pt6 : equalCheck (2^88) (gateAt .late 3 6) (.atom (fix10 6 pL3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL3Pt7 : equalCheck (2^90) (gateAt .late 3 7) (.atom (fix10 7 pL3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL3Pt8 : equalCheck (2^92) (gateAt .late 3 8) (.atom (fix10 8 pL3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedL3Pt9 : equalCheck (2^93) (gateAt .late 3 9) (.atom (fix10 9 pL3))=true := by decide

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
