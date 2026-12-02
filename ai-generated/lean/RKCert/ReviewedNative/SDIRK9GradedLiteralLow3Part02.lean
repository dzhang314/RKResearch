module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow3Part02 : List Role := [.pairSum true 3 0 1, .pairMix true 3 0 3, .pairSum true 3 0 3, .pairMix true 3 0 6, .pairSum true 3 0 6, .pairMix true 3 0 8, .pairSum true 3 0 8, .pairMix true 3 0 10, .pairSum true 3 0 10, .smallOut 3 0, .forward 3 1 0, .forward 3 1 1]

theorem checkedLow3Part02 : literalLow3Part02.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
