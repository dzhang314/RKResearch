module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack54Part07 : List Role := [.adjoint 5 4 2 0 2, .adjoint 5 4 2 0 3, .adjoint 5 4 2 0 4, .adjoint 5 4 2 0 5, .adjoint 5 4 2 0 6, .adjoint 5 4 2 0 7, .adjoint 5 4 2 0 8, .adjoint 5 4 2 0 9, .adjoint 5 4 2 0 10, .adjoint 5 4 2 0 11, .adjoint 5 4 2 0 12, .dualJoin 5 4 2 0 false 0]

theorem checkedBack54Part07 : literalBack54Part07.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
