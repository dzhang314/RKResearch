module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack51Part01 : List Role := [.adjoint 5 1 0 0 12, .dualJoin 5 1 0 0 false 0, .dualJoin 5 1 0 0 false 1, .dualJoin 5 1 0 0 false 2, .dualJoin 5 1 0 0 false 3, .dualJoin 5 1 0 0 false 4, .dualJoin 5 1 0 0 false 5, .dualJoin 5 1 0 0 false 6, .dualJoin 5 1 0 0 false 7, .dualJoin 5 1 0 0 false 8, .dualJoin 5 1 0 0 false 9, .dualJoin 5 1 0 0 false 10]

theorem checkedBack51Part01 : literalBack51Part01.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
