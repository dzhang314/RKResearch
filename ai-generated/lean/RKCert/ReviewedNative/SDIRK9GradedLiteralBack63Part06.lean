module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack63Part06 : List Role := [.dualJoin 6 3 1 0 true 4, .dualJoin 6 3 1 0 true 5, .dualJoin 6 3 1 0 true 6, .dualJoin 6 3 1 0 true 7, .dualJoin 6 3 1 0 true 8, .dualJoin 6 3 1 0 true 9, .dualJoin 6 3 1 0 true 10, .dualJoin 6 3 1 0 true 11, .dualJoin 6 3 1 0 true 12, .dualJoin 6 3 1 0 true 13]

theorem checkedBack63Part06 : literalBack63Part06.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
