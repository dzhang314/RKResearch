module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack61Part12 : List Role := [.dualJoin 6 1 0 3 false 8, .dualJoin 6 1 0 3 false 9, .dualJoin 6 1 0 3 false 10, .dualJoin 6 1 0 3 false 11, .dualJoin 6 1 0 3 false 12, .dualJoin 6 1 0 3 false 13, .dualJoin 6 1 0 3 true 0, .dualJoin 6 1 0 3 true 1, .dualJoin 6 1 0 3 true 2, .dualJoin 6 1 0 3 true 3, .dualJoin 6 1 0 3 true 4, .dualJoin 6 1 0 3 true 5]

theorem checkedBack61Part12 : literalBack61Part12.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
