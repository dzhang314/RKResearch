module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow4Part03 : List Role := [.forward 4 1 2, .forward 4 1 3, .forward 4 1 4, .forward 4 1 5, .forward 4 1 6, .forward 4 1 7, .forward 4 1 8, .forward 4 1 9, .forward 4 1 10, .forward 4 1 11, .forward 4 1 12, .pairMix false 4 1 1]

theorem checkedLow4Part03 : literalLow4Part03.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
