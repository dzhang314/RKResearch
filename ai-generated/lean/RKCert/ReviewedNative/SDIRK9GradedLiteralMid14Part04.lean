module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid14Part04 : List Role := [.midVec 1 4 0 2 2, .midVec 1 4 0 2 3, .midVec 1 4 0 2 4, .midVec 1 4 0 2 5, .midVec 1 4 0 2 6, .midVec 1 4 0 2 7, .midVec 1 4 0 2 8, .midVec 1 4 0 2 9, .midVec 1 4 0 2 10, .midVec 1 4 0 2 11, .midVec 1 4 0 2 12, .midVec 1 4 0 2 13]

theorem checkedMid14Part04 : literalMid14Part04.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
