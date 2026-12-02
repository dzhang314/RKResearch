module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack52Part06 : List Role := [.dualJoin 5 2 0 1 true 4, .dualJoin 5 2 0 1 true 5, .dualJoin 5 2 0 1 true 6, .dualJoin 5 2 0 1 true 7, .dualJoin 5 2 0 1 true 8, .dualJoin 5 2 0 1 true 9, .dualJoin 5 2 0 1 true 10, .dualJoin 5 2 0 1 true 11, .dualJoin 5 2 0 1 true 12, .dualJoin 5 2 0 1 true 13, .adjoint 5 2 0 2 0, .adjoint 5 2 0 2 1]

theorem checkedBack52Part06 : literalBack52Part06.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
