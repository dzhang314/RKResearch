module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow3Part04 : List Role := [.pairSum false 3 1 1, .pairMix false 3 1 3, .pairSum false 3 1 3, .pairMix false 3 1 6, .pairSum false 3 1 6, .pairMix false 3 1 8, .pairSum false 3 1 8, .pairMix false 3 1 10, .pairSum false 3 1 10, .pairMix true 3 1 1, .pairSum true 3 1 1, .pairMix true 3 1 3]

theorem checkedLow3Part04 : literalLow3Part04.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
