module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack51Part19 : List Role := [.dualJoin 5 1 0 5 false 10, .dualJoin 5 1 0 5 false 11, .dualJoin 5 1 0 5 false 12, .dualJoin 5 1 0 5 false 13, .dualJoin 5 1 0 5 true 0, .dualJoin 5 1 0 5 true 1, .dualJoin 5 1 0 5 true 2, .dualJoin 5 1 0 5 true 3, .dualJoin 5 1 0 5 true 4, .dualJoin 5 1 0 5 true 5, .dualJoin 5 1 0 5 true 6, .dualJoin 5 1 0 5 true 7]

theorem checkedBack51Part19 : literalBack51Part19.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
