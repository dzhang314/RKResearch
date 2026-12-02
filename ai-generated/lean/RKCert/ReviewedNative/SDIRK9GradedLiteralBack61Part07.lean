module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack61Part07 : List Role := [.adjoint 6 1 0 2 2, .adjoint 6 1 0 2 3, .adjoint 6 1 0 2 4, .adjoint 6 1 0 2 5, .adjoint 6 1 0 2 6, .adjoint 6 1 0 2 7, .adjoint 6 1 0 2 8, .adjoint 6 1 0 2 9, .adjoint 6 1 0 2 10, .adjoint 6 1 0 2 11, .adjoint 6 1 0 2 12, .dualJoin 6 1 0 2 false 0]

theorem checkedBack61Part07 : literalBack61Part07.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
