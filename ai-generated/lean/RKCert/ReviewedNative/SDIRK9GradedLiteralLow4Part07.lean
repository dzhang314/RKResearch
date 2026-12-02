module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow4Part07 : List Role := [.pairSum false 4 2 3, .pairMix false 4 2 6, .pairSum false 4 2 6, .pairMix false 4 2 8, .pairSum false 4 2 8, .pairMix false 4 2 10, .pairSum false 4 2 10, .pairMix true 4 2 1, .pairSum true 4 2 1, .pairMix true 4 2 3, .pairSum true 4 2 3, .pairMix true 4 2 6]

theorem checkedLow4Part07 : literalLow4Part07.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
