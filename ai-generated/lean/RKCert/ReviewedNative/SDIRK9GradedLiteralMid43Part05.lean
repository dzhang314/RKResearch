module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid43Part05 : List Role := [.midVec 4 3 1 1 6, .midVec 4 3 1 1 7, .midVec 4 3 1 1 8, .midVec 4 3 1 1 9, .midVec 4 3 1 1 10, .midVec 4 3 1 1 11, .midVec 4 3 1 1 12, .midVec 4 3 1 1 13, .midRow 4 3 1 1 0, .midRow 4 3 1 1 1, .midRow 4 3 1 1 2, .midRow 4 3 1 1 3]

theorem checkedMid43Part05 : literalMid43Part05.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
