module

public import RKCert.ReviewedNative.SDIRK8MarkSecE4Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE4Pt5 : equalCheck (2^90) (gateAt .early 4 5) (.atom (fix10 5 pE4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE4Pt6 : equalCheck (2^93) (gateAt .early 4 6) (.atom (fix10 6 pE4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE4Pt7 : equalCheck (2^95) (gateAt .early 4 7) (.atom (fix10 7 pE4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE4Pt8 : equalCheck (2^97) (gateAt .early 4 8) (.atom (fix10 8 pE4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE4Pt9 : equalCheck (2^98) (gateAt .early 4 9) (.atom (fix10 9 pE4))=true := by decide

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
