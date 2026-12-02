module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack53Part12 : List Role := [.dualJoin 5 3 1 1 false 8, .dualJoin 5 3 1 1 false 9, .dualJoin 5 3 1 1 false 10, .dualJoin 5 3 1 1 false 11, .dualJoin 5 3 1 1 false 12, .dualJoin 5 3 1 1 false 13, .dualJoin 5 3 1 1 true 0, .dualJoin 5 3 1 1 true 1, .dualJoin 5 3 1 1 true 2, .dualJoin 5 3 1 1 true 3, .dualJoin 5 3 1 1 true 4, .dualJoin 5 3 1 1 true 5]

theorem checkedBack53Part12 : literalBack53Part12.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
