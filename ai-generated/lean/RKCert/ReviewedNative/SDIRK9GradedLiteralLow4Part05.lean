module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow4Part05 : List Role := [.pairSum true 4 1 3, .pairMix true 4 1 6, .pairSum true 4 1 6, .pairMix true 4 1 8, .pairSum true 4 1 8, .pairMix true 4 1 10, .pairSum true 4 1 10, .smallOut 4 1, .forward 4 2 0, .forward 4 2 1, .forward 4 2 2, .forward 4 2 3]

theorem checkedLow4Part05 : literalLow4Part05.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
