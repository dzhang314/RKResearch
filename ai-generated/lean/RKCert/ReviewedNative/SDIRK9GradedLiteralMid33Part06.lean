module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid33Part06 : List Role := [.midVec 3 3 1 1 12, .midVec 3 3 1 1 13, .midRow 3 3 1 1 0, .midRow 3 3 1 1 1, .midRow 3 3 1 1 2, .midRow 3 3 1 1 3, .midRow 3 3 1 1 4, .midRow 3 3 1 1 5]

theorem checkedMid33Part06 : literalMid33Part06.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
