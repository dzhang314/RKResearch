module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid41Part05 : List Role := [.midRow 4 1 2 0 0, .midRow 4 1 2 0 1, .midRow 4 1 2 0 2, .midRow 4 1 2 0 3, .midRow 4 1 2 0 4, .midRow 4 1 2 0 5, .midRow 4 1 2 0 6, .midRow 4 1 2 0 7, .midRow 4 1 2 0 8]

theorem checkedMid41Part05 : literalMid41Part05.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
