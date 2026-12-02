module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack72Part03 : List Role := [.dualJoin 7 2 0 0 true 9, .dualJoin 7 2 0 0 true 10, .dualJoin 7 2 0 0 true 11, .dualJoin 7 2 0 0 true 12, .dualJoin 7 2 0 0 true 13]

theorem checkedBack72Part03 : literalBack72Part03.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
