module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid43Part01 : List Role := [.midVec 4 3 0 0 12, .midVec 4 3 0 0 13, .midRow 4 3 0 0 0, .midRow 4 3 0 0 1, .midRow 4 3 0 0 2, .midRow 4 3 0 0 3, .midVec 4 3 0 1 0, .midVec 4 3 0 1 1, .midVec 4 3 0 1 2, .midVec 4 3 0 1 3, .midVec 4 3 0 1 4, .midVec 4 3 0 1 5]

theorem checkedMid43Part01 : literalMid43Part01.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
