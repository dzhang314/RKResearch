module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack71Part06 : List Role := [.dualJoin 7 1 0 1 true 4, .dualJoin 7 1 0 1 true 5, .dualJoin 7 1 0 1 true 6, .dualJoin 7 1 0 1 true 7, .dualJoin 7 1 0 1 true 8, .dualJoin 7 1 0 1 true 9, .dualJoin 7 1 0 1 true 10, .dualJoin 7 1 0 1 true 11, .dualJoin 7 1 0 1 true 12, .dualJoin 7 1 0 1 true 13]

theorem checkedBack71Part06 : literalBack71Part06.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
