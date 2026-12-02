module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack51Part17 : List Role := [.dualJoin 5 1 0 4 true 13, .adjoint 5 1 0 5 0, .adjoint 5 1 0 5 1, .adjoint 5 1 0 5 2, .adjoint 5 1 0 5 3, .adjoint 5 1 0 5 4, .adjoint 5 1 0 5 5, .adjoint 5 1 0 5 6, .adjoint 5 1 0 5 7, .adjoint 5 1 0 5 8, .adjoint 5 1 0 5 9, .adjoint 5 1 0 5 10]

theorem checkedBack51Part17 : literalBack51Part17.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
