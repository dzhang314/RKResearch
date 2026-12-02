module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid34Part07 : List Role := [.midVec 3 4 1 1 12, .midVec 3 4 1 1 13, .midRow 3 4 1 1 0, .midRow 3 4 1 1 1, .midRow 3 4 1 1 2, .midRow 3 4 1 1 3, .midVec 3 4 1 2 0, .midVec 3 4 1 2 1, .midVec 3 4 1 2 2, .midVec 3 4 1 2 3, .midVec 3 4 1 2 4, .midVec 3 4 1 2 5]

theorem checkedMid34Part07 : literalMid34Part07.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
