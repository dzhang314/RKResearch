module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack54Part05 : List Role := [.dualJoin 5 4 1 0 false 6, .dualJoin 5 4 1 0 false 7, .dualJoin 5 4 1 0 false 8, .dualJoin 5 4 1 0 false 9, .dualJoin 5 4 1 0 false 10, .dualJoin 5 4 1 0 false 11, .dualJoin 5 4 1 0 false 12, .dualJoin 5 4 1 0 false 13, .dualJoin 5 4 1 0 true 0, .dualJoin 5 4 1 0 true 1, .dualJoin 5 4 1 0 true 2, .dualJoin 5 4 1 0 true 3]

theorem checkedBack54Part05 : literalBack54Part05.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
