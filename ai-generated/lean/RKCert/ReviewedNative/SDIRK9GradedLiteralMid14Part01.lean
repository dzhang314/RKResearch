module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid14Part01 : List Role := [.midVec 1 4 0 0 12, .midVec 1 4 0 0 13, .midRow 1 4 0 0 0, .midRow 1 4 0 0 1, .midRow 1 4 0 0 2, .midRow 1 4 0 0 3, .midRow 1 4 0 0 4, .midRow 1 4 0 0 5, .midRow 1 4 0 0 6, .midRow 1 4 0 0 7, .midRow 1 4 0 0 8, .midVec 1 4 0 1 0]

theorem checkedMid14Part01 : literalMid14Part01.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
