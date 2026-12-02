module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack54Part09 : List Role := [.dualJoin 5 4 2 0 false 13, .dualJoin 5 4 2 0 true 0, .dualJoin 5 4 2 0 true 1, .dualJoin 5 4 2 0 true 2, .dualJoin 5 4 2 0 true 3, .dualJoin 5 4 2 0 true 4, .dualJoin 5 4 2 0 true 5, .dualJoin 5 4 2 0 true 6, .dualJoin 5 4 2 0 true 7, .dualJoin 5 4 2 0 true 8, .dualJoin 5 4 2 0 true 9, .dualJoin 5 4 2 0 true 10]

theorem checkedBack54Part09 : literalBack54Part09.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
