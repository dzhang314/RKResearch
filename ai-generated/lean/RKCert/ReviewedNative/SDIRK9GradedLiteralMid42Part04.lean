module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalMid42Part04 : List Role := [.midVec 4 2 2 0 8, .midVec 4 2 2 0 9, .midVec 4 2 2 0 10, .midVec 4 2 2 0 11, .midVec 4 2 2 0 12, .midVec 4 2 2 0 13, .midRow 4 2 2 0 0, .midRow 4 2 2 0 1, .midRow 4 2 2 0 2, .midRow 4 2 2 0 3, .midRow 4 2 2 0 4, .midRow 4 2 2 0 5]

theorem checkedMid42Part04 : literalMid42Part04.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
