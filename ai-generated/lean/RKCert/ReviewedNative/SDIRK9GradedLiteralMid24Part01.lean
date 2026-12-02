module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid24Part01 : List Role := [.midVec 2 4 0 0 12, .midVec 2 4 0 0 13, .midRow 2 4 0 0 0, .midRow 2 4 0 0 1, .midRow 2 4 0 0 2, .midRow 2 4 0 0 3, .midRow 2 4 0 0 4, .midRow 2 4 0 0 5, .midVec 2 4 0 1 0, .midVec 2 4 0 1 1, .midVec 2 4 0 1 2, .midVec 2 4 0 1 3]

theorem checkedMid24Part01 : literalMid24Part01.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
