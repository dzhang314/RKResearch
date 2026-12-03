module

public import RKCert.ReviewedNative.SDIRK8MarkSecC3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC3Pt5 : equalCheck (2^85) (gateAt .central 3 5) (.atom (fix10 5 pC3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC3Pt6 : equalCheck (2^88) (gateAt .central 3 6) (.atom (fix10 6 pC3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC3Pt7 : equalCheck (2^90) (gateAt .central 3 7) (.atom (fix10 7 pC3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC3Pt8 : equalCheck (2^92) (gateAt .central 3 8) (.atom (fix10 8 pC3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC3Pt9 : equalCheck (2^93) (gateAt .central 3 9) (.atom (fix10 9 pC3))=true := by decide

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
