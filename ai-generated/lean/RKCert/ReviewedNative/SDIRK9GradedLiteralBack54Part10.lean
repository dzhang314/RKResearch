module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack54Part10 : List Role := [.dualJoin 5 4 2 0 true 11, .dualJoin 5 4 2 0 true 12, .dualJoin 5 4 2 0 true 13]

theorem checkedBack54Part10 : literalBack54Part10.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
