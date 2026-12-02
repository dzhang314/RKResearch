module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid34Part04 : List Role := [.midVec 3 4 0 2 12, .midVec 3 4 0 2 13, .midRow 3 4 0 2 0, .midRow 3 4 0 2 1, .midRow 3 4 0 2 2, .midRow 3 4 0 2 3, .midVec 3 4 1 0 0, .midVec 3 4 1 0 1, .midVec 3 4 1 0 2, .midVec 3 4 1 0 3, .midVec 3 4 1 0 4, .midVec 3 4 1 0 5]

theorem checkedMid34Part04 : literalMid34Part04.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
