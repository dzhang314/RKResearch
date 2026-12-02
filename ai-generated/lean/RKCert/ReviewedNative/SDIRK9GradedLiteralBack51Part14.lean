module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack51Part14 : List Role := [.adjoint 5 1 0 4 4, .adjoint 5 1 0 4 5, .adjoint 5 1 0 4 6, .adjoint 5 1 0 4 7, .adjoint 5 1 0 4 8, .adjoint 5 1 0 4 9, .adjoint 5 1 0 4 10, .adjoint 5 1 0 4 11, .adjoint 5 1 0 4 12, .dualJoin 5 1 0 4 false 0, .dualJoin 5 1 0 4 false 1, .dualJoin 5 1 0 4 false 2]

theorem checkedBack51Part14 : literalBack51Part14.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
