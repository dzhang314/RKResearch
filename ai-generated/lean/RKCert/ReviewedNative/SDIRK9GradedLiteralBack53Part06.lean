module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack53Part06 : List Role := [.dualJoin 5 3 0 1 true 4, .dualJoin 5 3 0 1 true 5, .dualJoin 5 3 0 1 true 6, .dualJoin 5 3 0 1 true 7, .dualJoin 5 3 0 1 true 8, .dualJoin 5 3 0 1 true 9, .dualJoin 5 3 0 1 true 10, .dualJoin 5 3 0 1 true 11, .dualJoin 5 3 0 1 true 12, .dualJoin 5 3 0 1 true 13, .adjoint 5 3 1 0 0, .adjoint 5 3 1 0 1]

theorem checkedBack53Part06 : literalBack53Part06.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
