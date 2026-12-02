module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack52Part09 : List Role := [.dualJoin 5 2 0 2 false 13, .dualJoin 5 2 0 2 true 0, .dualJoin 5 2 0 2 true 1, .dualJoin 5 2 0 2 true 2, .dualJoin 5 2 0 2 true 3, .dualJoin 5 2 0 2 true 4, .dualJoin 5 2 0 2 true 5, .dualJoin 5 2 0 2 true 6, .dualJoin 5 2 0 2 true 7, .dualJoin 5 2 0 2 true 8, .dualJoin 5 2 0 2 true 9, .dualJoin 5 2 0 2 true 10]

theorem checkedBack52Part09 : literalBack52Part09.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
