module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack53Part00 : List Role := [.adjoint 5 3 0 0 0, .adjoint 5 3 0 0 1, .adjoint 5 3 0 0 2, .adjoint 5 3 0 0 3, .adjoint 5 3 0 0 4, .adjoint 5 3 0 0 5, .adjoint 5 3 0 0 6, .adjoint 5 3 0 0 7, .adjoint 5 3 0 0 8, .adjoint 5 3 0 0 9, .adjoint 5 3 0 0 10, .adjoint 5 3 0 0 11]

theorem checkedBack53Part00 : literalBack53Part00.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
