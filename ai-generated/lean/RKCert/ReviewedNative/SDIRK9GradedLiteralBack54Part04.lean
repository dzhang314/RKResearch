module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack54Part04 : List Role := [.adjoint 5 4 1 0 7, .adjoint 5 4 1 0 8, .adjoint 5 4 1 0 9, .adjoint 5 4 1 0 10, .adjoint 5 4 1 0 11, .adjoint 5 4 1 0 12, .dualJoin 5 4 1 0 false 0, .dualJoin 5 4 1 0 false 1, .dualJoin 5 4 1 0 false 2, .dualJoin 5 4 1 0 false 3, .dualJoin 5 4 1 0 false 4, .dualJoin 5 4 1 0 false 5]

theorem checkedBack54Part04 : literalBack54Part04.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
