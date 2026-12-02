module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid24Part04 : List Role := [.midVec 2 4 0 2 8, .midVec 2 4 0 2 9, .midVec 2 4 0 2 10, .midVec 2 4 0 2 11, .midVec 2 4 0 2 12, .midVec 2 4 0 2 13, .midRow 2 4 0 2 0, .midRow 2 4 0 2 1, .midRow 2 4 0 2 2, .midRow 2 4 0 2 3, .midRow 2 4 0 2 4, .midRow 2 4 0 2 5]

theorem checkedMid24Part04 : literalMid24Part04.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
