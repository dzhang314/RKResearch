module

public import RKCert.ReviewedNative.SDIRK8MarkSecE3Data

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedProjection
open MarkedCell LostHead CenteredRead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE3Pt0 : equalCheck (2^55) (gateAt .early 3 0) (.atom (fix10 0 pE3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE3Pt1 : equalCheck (2^59) (gateAt .early 3 1) (.atom (fix10 1 pE3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE3Pt2 : equalCheck (2^70) (gateAt .early 3 2) (.atom (fix10 2 pE3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE3Pt3 : equalCheck (2^77) (gateAt .early 3 3) (.atom (fix10 3 pE3))=true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem packedE3Pt4 : equalCheck (2^82) (gateAt .early 3 4) (.atom (fix10 4 pE3))=true := by decide

end RKResearch.Certified.Graded.DepthEight.MarkedProjection
