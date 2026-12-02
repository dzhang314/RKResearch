module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack51Part05 : List Role := [.dualJoin 5 1 0 1 false 6, .dualJoin 5 1 0 1 false 7, .dualJoin 5 1 0 1 false 8, .dualJoin 5 1 0 1 false 9, .dualJoin 5 1 0 1 false 10, .dualJoin 5 1 0 1 false 11, .dualJoin 5 1 0 1 false 12, .dualJoin 5 1 0 1 false 13, .dualJoin 5 1 0 1 true 0, .dualJoin 5 1 0 1 true 1, .dualJoin 5 1 0 1 true 2, .dualJoin 5 1 0 1 true 3]

theorem checkedBack51Part05 : literalBack51Part05.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
