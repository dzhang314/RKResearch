module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid33Part01 : List Role := [.midVec 3 3 0 0 12, .midVec 3 3 0 0 13, .midRow 3 3 0 0 0, .midRow 3 3 0 0 1, .midRow 3 3 0 0 2, .midRow 3 3 0 0 3, .midRow 3 3 0 0 4, .midRow 3 3 0 0 5, .midVec 3 3 0 1 0, .midVec 3 3 0 1 1, .midVec 3 3 0 1 2, .midVec 3 3 0 1 3]

theorem checkedMid33Part01 : literalMid33Part01.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
