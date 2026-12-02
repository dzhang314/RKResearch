module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow3Part01 : List Role := [.forward 3 0 12, .pairMix false 3 0 1, .pairSum false 3 0 1, .pairMix false 3 0 3, .pairSum false 3 0 3, .pairMix false 3 0 6, .pairSum false 3 0 6, .pairMix false 3 0 8, .pairSum false 3 0 8, .pairMix false 3 0 10, .pairSum false 3 0 10, .pairMix true 3 0 1]

theorem checkedLow3Part01 : literalLow3Part01.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
