module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid44Part08 : List Role := [.midVec 4 4 2 0 0, .midVec 4 4 2 0 1, .midVec 4 4 2 0 2, .midVec 4 4 2 0 3, .midVec 4 4 2 0 4, .midVec 4 4 2 0 5, .midVec 4 4 2 0 6, .midVec 4 4 2 0 7, .midVec 4 4 2 0 8, .midVec 4 4 2 0 9, .midVec 4 4 2 0 10, .midVec 4 4 2 0 11]

theorem checkedMid44Part08 : literalMid44Part08.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
