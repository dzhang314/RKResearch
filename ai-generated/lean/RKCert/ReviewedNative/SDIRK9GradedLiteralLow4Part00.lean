module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow4Part00 : List Role := [.forward 4 0 0, .forward 4 0 1, .forward 4 0 2, .forward 4 0 3, .forward 4 0 4, .forward 4 0 5, .forward 4 0 6, .forward 4 0 7, .forward 4 0 8, .forward 4 0 9, .forward 4 0 10, .forward 4 0 11]

theorem checkedLow4Part00 : literalLow4Part00.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
