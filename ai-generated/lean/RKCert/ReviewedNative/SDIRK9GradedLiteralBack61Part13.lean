module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack61Part13 : List Role := [.dualJoin 6 1 0 3 true 6, .dualJoin 6 1 0 3 true 7, .dualJoin 6 1 0 3 true 8, .dualJoin 6 1 0 3 true 9, .dualJoin 6 1 0 3 true 10, .dualJoin 6 1 0 3 true 11, .dualJoin 6 1 0 3 true 12, .dualJoin 6 1 0 3 true 13]

theorem checkedBack61Part13 : literalBack61Part13.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
