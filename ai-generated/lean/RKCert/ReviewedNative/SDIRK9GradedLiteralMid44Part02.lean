module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid44Part02 : List Role := [.midVec 4 4 0 1 8, .midVec 4 4 0 1 9, .midVec 4 4 0 1 10, .midVec 4 4 0 1 11, .midVec 4 4 0 1 12, .midVec 4 4 0 1 13, .midRow 4 4 0 1 0, .midRow 4 4 0 1 1, .midVec 4 4 0 2 0, .midVec 4 4 0 2 1, .midVec 4 4 0 2 2, .midVec 4 4 0 2 3]

theorem checkedMid44Part02 : literalMid44Part02.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
