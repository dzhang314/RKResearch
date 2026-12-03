module

public import RKCert.ReviewedNative.SDIRK8MarkSecE4Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE4Pt0 : equalCheck (2^60) (gateAt .early 4 0) (.atom (fix10 0 pE4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE4Pt1 : equalCheck (2^63) (gateAt .early 4 1) (.atom (fix10 1 pE4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE4Pt2 : equalCheck (2^74) (gateAt .early 4 2) (.atom (fix10 2 pE4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE4Pt3 : equalCheck (2^82) (gateAt .early 4 3) (.atom (fix10 3 pE4))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE4Pt4 : equalCheck (2^87) (gateAt .early 4 4) (.atom (fix10 4 pE4))=true := by decide

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
