module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack71Part03 : List Role := [.dualJoin 7 1 0 0 true 9, .dualJoin 7 1 0 0 true 10, .dualJoin 7 1 0 0 true 11, .dualJoin 7 1 0 0 true 12, .dualJoin 7 1 0 0 true 13, .adjoint 7 1 0 1 0, .adjoint 7 1 0 1 1, .adjoint 7 1 0 1 2, .adjoint 7 1 0 1 3, .adjoint 7 1 0 1 4, .adjoint 7 1 0 1 5, .adjoint 7 1 0 1 6]

theorem checkedBack71Part03 : literalBack71Part03.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
