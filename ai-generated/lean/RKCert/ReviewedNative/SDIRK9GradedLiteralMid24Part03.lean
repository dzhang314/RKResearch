module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid24Part03 : List Role := [.midRow 2 4 0 1 2, .midRow 2 4 0 1 3, .midRow 2 4 0 1 4, .midRow 2 4 0 1 5, .midVec 2 4 0 2 0, .midVec 2 4 0 2 1, .midVec 2 4 0 2 2, .midVec 2 4 0 2 3, .midVec 2 4 0 2 4, .midVec 2 4 0 2 5, .midVec 2 4 0 2 6, .midVec 2 4 0 2 7]

theorem checkedMid24Part03 : literalMid24Part03.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
