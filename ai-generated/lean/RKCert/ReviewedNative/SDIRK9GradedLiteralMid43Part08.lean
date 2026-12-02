module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid43Part08 : List Role := [.midVec 4 3 2 1 6, .midVec 4 3 2 1 7, .midVec 4 3 2 1 8, .midVec 4 3 2 1 9, .midVec 4 3 2 1 10, .midVec 4 3 2 1 11, .midVec 4 3 2 1 12, .midVec 4 3 2 1 13, .midRow 4 3 2 1 0, .midRow 4 3 2 1 1, .midRow 4 3 2 1 2, .midRow 4 3 2 1 3]

theorem checkedMid43Part08 : literalMid43Part08.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
