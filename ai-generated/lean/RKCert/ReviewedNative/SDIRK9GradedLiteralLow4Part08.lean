module

public import RKCert.ReviewedNative.SDIRK9GradedActualChecks

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def literalLow4Part08 : List Role := [.pairSum true 4 2 6, .pairMix true 4 2 8, .pairSum true 4 2 8, .pairMix true 4 2 10, .pairSum true 4 2 10, .smallOut 4 2]

theorem checkedLow4Part08 : literalLow4Part08.all casePaid=true := by decide +kernel

end RKResearch.Certified.SDIRK9Graded
