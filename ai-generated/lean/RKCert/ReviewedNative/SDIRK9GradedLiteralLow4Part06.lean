module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow4Part06 : List Role := [.forward 4 2 4, .forward 4 2 5, .forward 4 2 6, .forward 4 2 7, .forward 4 2 8, .forward 4 2 9, .forward 4 2 10, .forward 4 2 11, .forward 4 2 12, .pairMix false 4 2 1, .pairSum false 4 2 1, .pairMix false 4 2 3]

theorem checkedLow4Part06 : literalLow4Part06.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
