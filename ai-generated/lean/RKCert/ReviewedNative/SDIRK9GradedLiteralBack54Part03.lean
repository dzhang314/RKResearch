module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack54Part03 : List Role := [.dualJoin 5 4 0 0 true 9, .dualJoin 5 4 0 0 true 10, .dualJoin 5 4 0 0 true 11, .dualJoin 5 4 0 0 true 12, .dualJoin 5 4 0 0 true 13, .adjoint 5 4 1 0 0, .adjoint 5 4 1 0 1, .adjoint 5 4 1 0 2, .adjoint 5 4 1 0 3, .adjoint 5 4 1 0 4, .adjoint 5 4 1 0 5, .adjoint 5 4 1 0 6]

theorem checkedBack54Part03 : literalBack54Part03.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
