module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack81Part03 : List Role := [.dualJoin 8 1 0 0 true 9, .dualJoin 8 1 0 0 true 10, .dualJoin 8 1 0 0 true 11, .dualJoin 8 1 0 0 true 12, .dualJoin 8 1 0 0 true 13]

theorem checkedBack81Part03 : literalBack81Part03.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
