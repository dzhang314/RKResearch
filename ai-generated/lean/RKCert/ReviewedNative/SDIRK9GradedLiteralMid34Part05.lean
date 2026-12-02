module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid34Part05 : List Role := [.midVec 3 4 1 0 6, .midVec 3 4 1 0 7, .midVec 3 4 1 0 8, .midVec 3 4 1 0 9, .midVec 3 4 1 0 10, .midVec 3 4 1 0 11, .midVec 3 4 1 0 12, .midVec 3 4 1 0 13, .midRow 3 4 1 0 0, .midRow 3 4 1 0 1, .midRow 3 4 1 0 2, .midRow 3 4 1 0 3]

theorem checkedMid34Part05 : literalMid34Part05.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
