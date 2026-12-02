module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack51Part16 : List Role := [.dualJoin 5 1 0 4 true 1, .dualJoin 5 1 0 4 true 2, .dualJoin 5 1 0 4 true 3, .dualJoin 5 1 0 4 true 4, .dualJoin 5 1 0 4 true 5, .dualJoin 5 1 0 4 true 6, .dualJoin 5 1 0 4 true 7, .dualJoin 5 1 0 4 true 8, .dualJoin 5 1 0 4 true 9, .dualJoin 5 1 0 4 true 10, .dualJoin 5 1 0 4 true 11, .dualJoin 5 1 0 4 true 12]

theorem checkedBack51Part16 : literalBack51Part16.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
