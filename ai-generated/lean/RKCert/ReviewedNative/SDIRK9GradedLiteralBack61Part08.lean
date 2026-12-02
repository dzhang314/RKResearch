module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack61Part08 : List Role := [.dualJoin 6 1 0 2 false 1, .dualJoin 6 1 0 2 false 2, .dualJoin 6 1 0 2 false 3, .dualJoin 6 1 0 2 false 4, .dualJoin 6 1 0 2 false 5, .dualJoin 6 1 0 2 false 6, .dualJoin 6 1 0 2 false 7, .dualJoin 6 1 0 2 false 8, .dualJoin 6 1 0 2 false 9, .dualJoin 6 1 0 2 false 10, .dualJoin 6 1 0 2 false 11, .dualJoin 6 1 0 2 false 12]

theorem checkedBack61Part08 : literalBack61Part08.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
