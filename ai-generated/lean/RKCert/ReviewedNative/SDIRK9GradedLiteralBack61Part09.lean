module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack61Part09 : List Role := [.dualJoin 6 1 0 2 false 13, .dualJoin 6 1 0 2 true 0, .dualJoin 6 1 0 2 true 1, .dualJoin 6 1 0 2 true 2, .dualJoin 6 1 0 2 true 3, .dualJoin 6 1 0 2 true 4, .dualJoin 6 1 0 2 true 5, .dualJoin 6 1 0 2 true 6, .dualJoin 6 1 0 2 true 7, .dualJoin 6 1 0 2 true 8, .dualJoin 6 1 0 2 true 9, .dualJoin 6 1 0 2 true 10]

theorem checkedBack61Part09 : literalBack61Part09.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
