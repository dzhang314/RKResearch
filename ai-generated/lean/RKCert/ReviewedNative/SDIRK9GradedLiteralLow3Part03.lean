module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow3Part03 : List Role := [.forward 3 1 2, .forward 3 1 3, .forward 3 1 4, .forward 3 1 5, .forward 3 1 6, .forward 3 1 7, .forward 3 1 8, .forward 3 1 9, .forward 3 1 10, .forward 3 1 11, .forward 3 1 12, .pairMix false 3 1 1]

theorem checkedLow3Part03 : literalLow3Part03.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
