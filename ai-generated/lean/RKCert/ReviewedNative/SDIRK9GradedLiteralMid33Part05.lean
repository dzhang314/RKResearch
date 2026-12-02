module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid33Part05 : List Role := [.midVec 3 3 1 1 0, .midVec 3 3 1 1 1, .midVec 3 3 1 1 2, .midVec 3 3 1 1 3, .midVec 3 3 1 1 4, .midVec 3 3 1 1 5, .midVec 3 3 1 1 6, .midVec 3 3 1 1 7, .midVec 3 3 1 1 8, .midVec 3 3 1 1 9, .midVec 3 3 1 1 10, .midVec 3 3 1 1 11]

theorem checkedMid33Part05 : literalMid33Part05.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
