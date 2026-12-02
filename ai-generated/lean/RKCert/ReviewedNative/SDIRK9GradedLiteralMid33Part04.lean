module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid33Part04 : List Role := [.midVec 3 3 1 0 8, .midVec 3 3 1 0 9, .midVec 3 3 1 0 10, .midVec 3 3 1 0 11, .midVec 3 3 1 0 12, .midVec 3 3 1 0 13, .midRow 3 3 1 0 0, .midRow 3 3 1 0 1, .midRow 3 3 1 0 2, .midRow 3 3 1 0 3, .midRow 3 3 1 0 4, .midRow 3 3 1 0 5]

theorem checkedMid33Part04 : literalMid33Part04.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
