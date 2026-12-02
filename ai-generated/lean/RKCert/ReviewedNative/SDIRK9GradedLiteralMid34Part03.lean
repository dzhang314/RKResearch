module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid34Part03 : List Role := [.midVec 3 4 0 2 0, .midVec 3 4 0 2 1, .midVec 3 4 0 2 2, .midVec 3 4 0 2 3, .midVec 3 4 0 2 4, .midVec 3 4 0 2 5, .midVec 3 4 0 2 6, .midVec 3 4 0 2 7, .midVec 3 4 0 2 8, .midVec 3 4 0 2 9, .midVec 3 4 0 2 10, .midVec 3 4 0 2 11]

theorem checkedMid34Part03 : literalMid34Part03.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
