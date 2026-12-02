module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack53Part02 : List Role := [.dualJoin 5 3 0 0 false 11, .dualJoin 5 3 0 0 false 12, .dualJoin 5 3 0 0 false 13, .dualJoin 5 3 0 0 true 0, .dualJoin 5 3 0 0 true 1, .dualJoin 5 3 0 0 true 2, .dualJoin 5 3 0 0 true 3, .dualJoin 5 3 0 0 true 4, .dualJoin 5 3 0 0 true 5, .dualJoin 5 3 0 0 true 6, .dualJoin 5 3 0 0 true 7, .dualJoin 5 3 0 0 true 8]

theorem checkedBack53Part02 : literalBack53Part02.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
