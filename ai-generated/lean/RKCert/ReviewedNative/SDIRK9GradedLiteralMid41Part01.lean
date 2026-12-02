module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid41Part01 : List Role := [.midVec 4 1 0 0 12, .midVec 4 1 0 0 13, .midRow 4 1 0 0 0, .midRow 4 1 0 0 1, .midRow 4 1 0 0 2, .midRow 4 1 0 0 3, .midRow 4 1 0 0 4, .midRow 4 1 0 0 5, .midRow 4 1 0 0 6, .midRow 4 1 0 0 7, .midRow 4 1 0 0 8, .midVec 4 1 1 0 0]

theorem checkedMid41Part01 : literalMid41Part01.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
