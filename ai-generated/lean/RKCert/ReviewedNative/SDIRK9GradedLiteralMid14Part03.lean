module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid14Part03 : List Role := [.midVec 1 4 0 1 13, .midRow 1 4 0 1 0, .midRow 1 4 0 1 1, .midRow 1 4 0 1 2, .midRow 1 4 0 1 3, .midRow 1 4 0 1 4, .midRow 1 4 0 1 5, .midRow 1 4 0 1 6, .midRow 1 4 0 1 7, .midRow 1 4 0 1 8, .midVec 1 4 0 2 0, .midVec 1 4 0 2 1]

theorem checkedMid14Part03 : literalMid14Part03.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
