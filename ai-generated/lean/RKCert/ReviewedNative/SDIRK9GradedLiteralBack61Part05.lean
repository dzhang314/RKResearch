module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack61Part05 : List Role := [.dualJoin 6 1 0 1 false 6, .dualJoin 6 1 0 1 false 7, .dualJoin 6 1 0 1 false 8, .dualJoin 6 1 0 1 false 9, .dualJoin 6 1 0 1 false 10, .dualJoin 6 1 0 1 false 11, .dualJoin 6 1 0 1 false 12, .dualJoin 6 1 0 1 false 13, .dualJoin 6 1 0 1 true 0, .dualJoin 6 1 0 1 true 1, .dualJoin 6 1 0 1 true 2, .dualJoin 6 1 0 1 true 3]

theorem checkedBack61Part05 : literalBack61Part05.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
