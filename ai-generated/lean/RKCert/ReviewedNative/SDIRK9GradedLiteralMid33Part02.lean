module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid33Part02 : List Role := [.midVec 3 3 0 1 4, .midVec 3 3 0 1 5, .midVec 3 3 0 1 6, .midVec 3 3 0 1 7, .midVec 3 3 0 1 8, .midVec 3 3 0 1 9, .midVec 3 3 0 1 10, .midVec 3 3 0 1 11, .midVec 3 3 0 1 12, .midVec 3 3 0 1 13, .midRow 3 3 0 1 0, .midRow 3 3 0 1 1]

theorem checkedMid33Part02 : literalMid33Part02.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
