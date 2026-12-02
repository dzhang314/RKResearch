module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid42Part01 : List Role := [.midVec 4 2 0 0 12, .midVec 4 2 0 0 13, .midRow 4 2 0 0 0, .midRow 4 2 0 0 1, .midRow 4 2 0 0 2, .midRow 4 2 0 0 3, .midRow 4 2 0 0 4, .midRow 4 2 0 0 5, .midVec 4 2 1 0 0, .midVec 4 2 1 0 1, .midVec 4 2 1 0 2, .midVec 4 2 1 0 3]

theorem checkedMid42Part01 : literalMid42Part01.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
