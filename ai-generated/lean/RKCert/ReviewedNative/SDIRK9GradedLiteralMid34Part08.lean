module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid34Part08 : List Role := [.midVec 3 4 1 2 6, .midVec 3 4 1 2 7, .midVec 3 4 1 2 8, .midVec 3 4 1 2 9, .midVec 3 4 1 2 10, .midVec 3 4 1 2 11, .midVec 3 4 1 2 12, .midVec 3 4 1 2 13, .midRow 3 4 1 2 0, .midRow 3 4 1 2 1, .midRow 3 4 1 2 2, .midRow 3 4 1 2 3]

theorem checkedMid34Part08 : literalMid34Part08.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
