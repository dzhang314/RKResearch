module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid24Part02 : List Role := [.midVec 2 4 0 1 4, .midVec 2 4 0 1 5, .midVec 2 4 0 1 6, .midVec 2 4 0 1 7, .midVec 2 4 0 1 8, .midVec 2 4 0 1 9, .midVec 2 4 0 1 10, .midVec 2 4 0 1 11, .midVec 2 4 0 1 12, .midVec 2 4 0 1 13, .midRow 2 4 0 1 0, .midRow 2 4 0 1 1]

theorem checkedMid24Part02 : literalMid24Part02.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
