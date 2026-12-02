module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow3Part00 : List Role := [.forward 3 0 0, .forward 3 0 1, .forward 3 0 2, .forward 3 0 3, .forward 3 0 4, .forward 3 0 5, .forward 3 0 6, .forward 3 0 7, .forward 3 0 8, .forward 3 0 9, .forward 3 0 10, .forward 3 0 11]

theorem checkedLow3Part00 : literalLow3Part00.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
