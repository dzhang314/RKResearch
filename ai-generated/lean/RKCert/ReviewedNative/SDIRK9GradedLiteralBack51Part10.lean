module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack51Part10 : List Role := [.dualJoin 5 1 0 2 true 11, .dualJoin 5 1 0 2 true 12, .dualJoin 5 1 0 2 true 13, .adjoint 5 1 0 3 0, .adjoint 5 1 0 3 1, .adjoint 5 1 0 3 2, .adjoint 5 1 0 3 3, .adjoint 5 1 0 3 4, .adjoint 5 1 0 3 5, .adjoint 5 1 0 3 6, .adjoint 5 1 0 3 7, .adjoint 5 1 0 3 8]

theorem checkedBack51Part10 : literalBack51Part10.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
