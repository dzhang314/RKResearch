module

public import RKCert.ReviewedNative.ERK10Q3TowerData

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_A8_11 : checkA packet 8 ⟨11,by decide⟩ = true := by decide +kernel
theorem chk_C8_11 : checkC packet 8 ⟨11,by decide⟩ = true := by decide +kernel

end RKResearch.Certified.ERK10Q3TowerData
