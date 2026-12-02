module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid14Part02 : List Role := [.midVec 1 4 0 1 1, .midVec 1 4 0 1 2, .midVec 1 4 0 1 3, .midVec 1 4 0 1 4, .midVec 1 4 0 1 5, .midVec 1 4 0 1 6, .midVec 1 4 0 1 7, .midVec 1 4 0 1 8, .midVec 1 4 0 1 9, .midVec 1 4 0 1 10, .midVec 1 4 0 1 11, .midVec 1 4 0 1 12]

theorem checkedMid14Part02 : literalMid14Part02.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
