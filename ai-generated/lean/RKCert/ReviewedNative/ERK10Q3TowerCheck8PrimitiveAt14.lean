module

public import RKCert.ReviewedNative.ERK10Q3TowerData

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chk_prim8_at14 :
    (scale (gDen packet 9) (primitive packet 8)) (14 : Fin 15) =
      combo packet 9 (primitive packet 8) (14 : Fin 15) := by decide +kernel

end RKResearch.Certified.ERK10Q3TowerData
