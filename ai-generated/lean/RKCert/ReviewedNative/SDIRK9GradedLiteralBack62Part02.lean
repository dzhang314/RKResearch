module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack62Part02 : List Role := [.dualJoin 6 2 0 0 false 11, .dualJoin 6 2 0 0 false 12, .dualJoin 6 2 0 0 false 13, .dualJoin 6 2 0 0 true 0, .dualJoin 6 2 0 0 true 1, .dualJoin 6 2 0 0 true 2, .dualJoin 6 2 0 0 true 3, .dualJoin 6 2 0 0 true 4, .dualJoin 6 2 0 0 true 5, .dualJoin 6 2 0 0 true 6, .dualJoin 6 2 0 0 true 7, .dualJoin 6 2 0 0 true 8]

theorem checkedBack62Part02 : literalBack62Part02.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
