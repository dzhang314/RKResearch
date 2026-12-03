module

public import RKCert.ReviewedNative.SDIRK8MarkSecC3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC3Pt0 : equalCheck (2^55) (gateAt .central 3 0) (.atom (fix10 0 pC3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC3Pt1 : equalCheck (2^58) (gateAt .central 3 1) (.atom (fix10 1 pC3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC3Pt2 : equalCheck (2^69) (gateAt .central 3 2) (.atom (fix10 2 pC3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC3Pt3 : equalCheck (2^77) (gateAt .central 3 3) (.atom (fix10 3 pC3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedC3Pt4 : equalCheck (2^82) (gateAt .central 3 4) (.atom (fix10 4 pC3))=true := by decide

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
