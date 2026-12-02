module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid34Part00 : List Role := [.midVec 3 4 0 0 0, .midVec 3 4 0 0 1, .midVec 3 4 0 0 2, .midVec 3 4 0 0 3, .midVec 3 4 0 0 4, .midVec 3 4 0 0 5, .midVec 3 4 0 0 6, .midVec 3 4 0 0 7, .midVec 3 4 0 0 8, .midVec 3 4 0 0 9, .midVec 3 4 0 0 10, .midVec 3 4 0 0 11]

theorem checkedMid34Part00 : literalMid34Part00.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
