module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid33Part03 : List Role := [.midRow 3 3 0 1 2, .midRow 3 3 0 1 3, .midRow 3 3 0 1 4, .midRow 3 3 0 1 5, .midVec 3 3 1 0 0, .midVec 3 3 1 0 1, .midVec 3 3 1 0 2, .midVec 3 3 1 0 3, .midVec 3 3 1 0 4, .midVec 3 3 1 0 5, .midVec 3 3 1 0 6, .midVec 3 3 1 0 7]

theorem checkedMid33Part03 : literalMid33Part03.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
