module

public import RKCert.ReviewedNative.ERK10Q3TowerData

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_A7_0 : checkA packet 7 ⟨0,by decide⟩ = true := by decide +kernel
theorem chk_C7_0 : checkC packet 7 ⟨0,by decide⟩ = true := by decide +kernel

end RKResearch.Certified.ERK10Q3TowerData
