module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid34Part02 : List Role := [.midVec 3 4 0 1 6, .midVec 3 4 0 1 7, .midVec 3 4 0 1 8, .midVec 3 4 0 1 9, .midVec 3 4 0 1 10, .midVec 3 4 0 1 11, .midVec 3 4 0 1 12, .midVec 3 4 0 1 13, .midRow 3 4 0 1 0, .midRow 3 4 0 1 1, .midRow 3 4 0 1 2, .midRow 3 4 0 1 3]

theorem checkedMid34Part02 : literalMid34Part02.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
