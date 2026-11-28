module

public import RKCert.ReviewedNative.ERK10Q3TowerData

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_product9_0 : ∀ i j, checkProduct packet 9 0 i j = true := by decide +kernel
theorem chk_silent9 : ∀ i, checkSilent packet 9 i = true := by decide +kernel

end RKResearch.Certified.ERK10Q3TowerData
