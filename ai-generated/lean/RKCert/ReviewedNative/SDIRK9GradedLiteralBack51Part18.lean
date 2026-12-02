module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack51Part18 : List Role := [.adjoint 5 1 0 5 11, .adjoint 5 1 0 5 12, .dualJoin 5 1 0 5 false 0, .dualJoin 5 1 0 5 false 1, .dualJoin 5 1 0 5 false 2, .dualJoin 5 1 0 5 false 3, .dualJoin 5 1 0 5 false 4, .dualJoin 5 1 0 5 false 5, .dualJoin 5 1 0 5 false 6, .dualJoin 5 1 0 5 false 7, .dualJoin 5 1 0 5 false 8, .dualJoin 5 1 0 5 false 9]

theorem checkedBack51Part18 : literalBack51Part18.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
