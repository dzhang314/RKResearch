module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack51Part20 : List Role := [.dualJoin 5 1 0 5 true 8, .dualJoin 5 1 0 5 true 9, .dualJoin 5 1 0 5 true 10, .dualJoin 5 1 0 5 true 11, .dualJoin 5 1 0 5 true 12, .dualJoin 5 1 0 5 true 13]

theorem checkedBack51Part20 : literalBack51Part20.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
