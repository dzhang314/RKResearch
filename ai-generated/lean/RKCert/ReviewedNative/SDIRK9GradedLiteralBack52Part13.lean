module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack52Part13 : List Role := [.dualJoin 5 2 0 3 true 6, .dualJoin 5 2 0 3 true 7, .dualJoin 5 2 0 3 true 8, .dualJoin 5 2 0 3 true 9, .dualJoin 5 2 0 3 true 10, .dualJoin 5 2 0 3 true 11, .dualJoin 5 2 0 3 true 12, .dualJoin 5 2 0 3 true 13]

theorem checkedBack52Part13 : literalBack52Part13.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
