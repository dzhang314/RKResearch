module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid42Part02 : List Role := [.midVec 4 2 1 0 4, .midVec 4 2 1 0 5, .midVec 4 2 1 0 6, .midVec 4 2 1 0 7, .midVec 4 2 1 0 8, .midVec 4 2 1 0 9, .midVec 4 2 1 0 10, .midVec 4 2 1 0 11, .midVec 4 2 1 0 12, .midVec 4 2 1 0 13, .midRow 4 2 1 0 0, .midRow 4 2 1 0 1]

theorem checkedMid42Part02 : literalMid42Part02.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
