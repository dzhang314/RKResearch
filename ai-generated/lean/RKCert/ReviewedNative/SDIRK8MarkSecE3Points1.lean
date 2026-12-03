module

public import RKCert.ReviewedNative.SDIRK8MarkSecE3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE3Pt5 : equalCheck (2^85) (gateAt .early 3 5) (.atom (fix10 5 pE3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE3Pt6 : equalCheck (2^88) (gateAt .early 3 6) (.atom (fix10 6 pE3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE3Pt7 : equalCheck (2^90) (gateAt .early 3 7) (.atom (fix10 7 pE3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE3Pt8 : equalCheck (2^92) (gateAt .early 3 8) (.atom (fix10 8 pE3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE3Pt9 : equalCheck (2^94) (gateAt .early 3 9) (.atom (fix10 9 pE3))=true := by decide

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
