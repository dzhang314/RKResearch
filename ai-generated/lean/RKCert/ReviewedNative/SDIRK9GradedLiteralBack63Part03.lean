module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack63Part03 : List Role := [.dualJoin 6 3 0 0 true 9, .dualJoin 6 3 0 0 true 10, .dualJoin 6 3 0 0 true 11, .dualJoin 6 3 0 0 true 12, .dualJoin 6 3 0 0 true 13, .adjoint 6 3 1 0 0, .adjoint 6 3 1 0 1, .adjoint 6 3 1 0 2, .adjoint 6 3 1 0 3, .adjoint 6 3 1 0 4, .adjoint 6 3 1 0 5, .adjoint 6 3 1 0 6]

theorem checkedBack63Part03 : literalBack63Part03.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
