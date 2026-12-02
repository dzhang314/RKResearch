module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalBack81Part01 : List Role := [.adjoint 8 1 0 0 12, .dualJoin 8 1 0 0 false 0, .dualJoin 8 1 0 0 false 1, .dualJoin 8 1 0 0 false 2, .dualJoin 8 1 0 0 false 3, .dualJoin 8 1 0 0 false 4, .dualJoin 8 1 0 0 false 5, .dualJoin 8 1 0 0 false 6, .dualJoin 8 1 0 0 false 7, .dualJoin 8 1 0 0 false 8, .dualJoin 8 1 0 0 false 9, .dualJoin 8 1 0 0 false 10]

theorem checkedBack81Part01 : literalBack81Part01.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
