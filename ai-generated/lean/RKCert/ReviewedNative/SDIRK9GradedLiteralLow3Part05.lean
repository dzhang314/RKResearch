module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow3Part05 : List Role := [.pairSum true 3 1 3, .pairMix true 3 1 6, .pairSum true 3 1 6, .pairMix true 3 1 8, .pairSum true 3 1 8, .pairMix true 3 1 10, .pairSum true 3 1 10, .smallOut 3 1]

theorem checkedLow3Part05 : literalLow3Part05.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
