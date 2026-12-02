module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack51Part11 : List Role := [.adjoint 5 1 0 3 9, .adjoint 5 1 0 3 10, .adjoint 5 1 0 3 11, .adjoint 5 1 0 3 12, .dualJoin 5 1 0 3 false 0, .dualJoin 5 1 0 3 false 1, .dualJoin 5 1 0 3 false 2, .dualJoin 5 1 0 3 false 3, .dualJoin 5 1 0 3 false 4, .dualJoin 5 1 0 3 false 5, .dualJoin 5 1 0 3 false 6, .dualJoin 5 1 0 3 false 7]

theorem checkedBack51Part11 : literalBack51Part11.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
