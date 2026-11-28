module

public import RKCert.ReviewedNative.ERK10Q3TowerData

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_A6_3 : checkA packet 6 ⟨3,by decide⟩ = true := by decide +kernel
theorem chk_C6_3 : checkC packet 6 ⟨3,by decide⟩ = true := by decide +kernel

end RKResearch.Certified.ERK10Q3TowerData
