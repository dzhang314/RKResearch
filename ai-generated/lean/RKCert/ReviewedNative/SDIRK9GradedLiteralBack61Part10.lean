module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack61Part10 : List Role := [.dualJoin 6 1 0 2 true 11, .dualJoin 6 1 0 2 true 12, .dualJoin 6 1 0 2 true 13, .adjoint 6 1 0 3 0, .adjoint 6 1 0 3 1, .adjoint 6 1 0 3 2, .adjoint 6 1 0 3 3, .adjoint 6 1 0 3 4, .adjoint 6 1 0 3 5, .adjoint 6 1 0 3 6, .adjoint 6 1 0 3 7, .adjoint 6 1 0 3 8]

theorem checkedBack61Part10 : literalBack61Part10.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
