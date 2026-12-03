module

public import RKCert.ReviewedNative.SDIRK8MarkSecC4Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC4Pt5 : equalCheck (2^90) (gateAt .central 4 5) (.atom (fix10 5 pC4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC4Pt6 : equalCheck (2^92) (gateAt .central 4 6) (.atom (fix10 6 pC4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC4Pt7 : equalCheck (2^95) (gateAt .central 4 7) (.atom (fix10 7 pC4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC4Pt8 : equalCheck (2^97) (gateAt .central 4 8) (.atom (fix10 8 pC4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC4Pt9 : equalCheck (2^98) (gateAt .central 4 9) (.atom (fix10 9 pC4))=true := by decide

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
