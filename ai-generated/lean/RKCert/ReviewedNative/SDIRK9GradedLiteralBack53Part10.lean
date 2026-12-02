module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack53Part10 : List Role := [.dualJoin 5 3 1 0 true 11, .dualJoin 5 3 1 0 true 12, .dualJoin 5 3 1 0 true 13, .adjoint 5 3 1 1 0, .adjoint 5 3 1 1 1, .adjoint 5 3 1 1 2, .adjoint 5 3 1 1 3, .adjoint 5 3 1 1 4, .adjoint 5 3 1 1 5, .adjoint 5 3 1 1 6, .adjoint 5 3 1 1 7, .adjoint 5 3 1 1 8]

theorem checkedBack53Part10 : literalBack53Part10.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
