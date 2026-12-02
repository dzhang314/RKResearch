module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack63Part05 : List Role := [.dualJoin 6 3 1 0 false 6, .dualJoin 6 3 1 0 false 7, .dualJoin 6 3 1 0 false 8, .dualJoin 6 3 1 0 false 9, .dualJoin 6 3 1 0 false 10, .dualJoin 6 3 1 0 false 11, .dualJoin 6 3 1 0 false 12, .dualJoin 6 3 1 0 false 13, .dualJoin 6 3 1 0 true 0, .dualJoin 6 3 1 0 true 1, .dualJoin 6 3 1 0 true 2, .dualJoin 6 3 1 0 true 3]

theorem checkedBack63Part05 : literalBack63Part05.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
