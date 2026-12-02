module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack62Part04 : List Role := [.adjoint 6 2 0 1 7, .adjoint 6 2 0 1 8, .adjoint 6 2 0 1 9, .adjoint 6 2 0 1 10, .adjoint 6 2 0 1 11, .adjoint 6 2 0 1 12, .dualJoin 6 2 0 1 false 0, .dualJoin 6 2 0 1 false 1, .dualJoin 6 2 0 1 false 2, .dualJoin 6 2 0 1 false 3, .dualJoin 6 2 0 1 false 4, .dualJoin 6 2 0 1 false 5]

theorem checkedBack62Part04 : literalBack62Part04.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
