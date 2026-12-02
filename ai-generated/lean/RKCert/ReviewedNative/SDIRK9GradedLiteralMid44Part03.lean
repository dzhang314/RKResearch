module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid44Part03 : List Role := [.midVec 4 4 0 2 4, .midVec 4 4 0 2 5, .midVec 4 4 0 2 6, .midVec 4 4 0 2 7, .midVec 4 4 0 2 8, .midVec 4 4 0 2 9, .midVec 4 4 0 2 10, .midVec 4 4 0 2 11, .midVec 4 4 0 2 12, .midVec 4 4 0 2 13, .midRow 4 4 0 2 0, .midRow 4 4 0 2 1]

theorem checkedMid44Part03 : literalMid44Part03.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
