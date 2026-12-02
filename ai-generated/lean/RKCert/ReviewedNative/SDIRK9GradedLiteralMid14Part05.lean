module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid14Part05 : List Role := [.midRow 1 4 0 2 0, .midRow 1 4 0 2 1, .midRow 1 4 0 2 2, .midRow 1 4 0 2 3, .midRow 1 4 0 2 4, .midRow 1 4 0 2 5, .midRow 1 4 0 2 6, .midRow 1 4 0 2 7, .midRow 1 4 0 2 8]

theorem checkedMid14Part05 : literalMid14Part05.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
