module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid43Part04 : List Role := [.midVec 4 3 1 0 12, .midVec 4 3 1 0 13, .midRow 4 3 1 0 0, .midRow 4 3 1 0 1, .midRow 4 3 1 0 2, .midRow 4 3 1 0 3, .midVec 4 3 1 1 0, .midVec 4 3 1 1 1, .midVec 4 3 1 1 2, .midVec 4 3 1 1 3, .midVec 4 3 1 1 4, .midVec 4 3 1 1 5]

theorem checkedMid43Part04 : literalMid43Part04.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
