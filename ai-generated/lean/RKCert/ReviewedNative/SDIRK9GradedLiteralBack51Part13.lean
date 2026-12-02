module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack51Part13 : List Role := [.dualJoin 5 1 0 3 true 6, .dualJoin 5 1 0 3 true 7, .dualJoin 5 1 0 3 true 8, .dualJoin 5 1 0 3 true 9, .dualJoin 5 1 0 3 true 10, .dualJoin 5 1 0 3 true 11, .dualJoin 5 1 0 3 true 12, .dualJoin 5 1 0 3 true 13, .adjoint 5 1 0 4 0, .adjoint 5 1 0 4 1, .adjoint 5 1 0 4 2, .adjoint 5 1 0 4 3]

theorem checkedBack51Part13 : literalBack51Part13.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
