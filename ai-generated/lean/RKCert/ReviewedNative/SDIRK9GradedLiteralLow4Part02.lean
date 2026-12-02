module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow4Part02 : List Role := [.pairSum true 4 0 1, .pairMix true 4 0 3, .pairSum true 4 0 3, .pairMix true 4 0 6, .pairSum true 4 0 6, .pairMix true 4 0 8, .pairSum true 4 0 8, .pairMix true 4 0 10, .pairSum true 4 0 10, .smallOut 4 0, .forward 4 1 0, .forward 4 1 1]

theorem checkedLow4Part02 : literalLow4Part02.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
