module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack61Part11 : List Role := [.adjoint 6 1 0 3 9, .adjoint 6 1 0 3 10, .adjoint 6 1 0 3 11, .adjoint 6 1 0 3 12, .dualJoin 6 1 0 3 false 0, .dualJoin 6 1 0 3 false 1, .dualJoin 6 1 0 3 false 2, .dualJoin 6 1 0 3 false 3, .dualJoin 6 1 0 3 false 4, .dualJoin 6 1 0 3 false 5, .dualJoin 6 1 0 3 false 6, .dualJoin 6 1 0 3 false 7]

theorem checkedBack61Part11 : literalBack61Part11.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
