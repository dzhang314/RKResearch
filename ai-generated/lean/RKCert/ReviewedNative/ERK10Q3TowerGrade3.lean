module

public import RKCert.ReviewedNative.ERK10Q3TowerData

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxSynthPendingDepth 100000
theorem chk_A3 : ∀ i, checkA packet 3 i = true := by decide +kernel
theorem chk_C3 : ∀ i, checkC packet 3 i = true := by decide +kernel
theorem chk_primitive3 : checkPrimitive packet 3 = true := by decide +kernel
theorem chk_silent3 : ∀ i, checkSilent packet 3 i = true := by decide +kernel
theorem chk_product3_0 : ∀ i j, checkProduct packet 3 0 i j = true := by decide +kernel
theorem chk_product3_1 : ∀ i j, checkProduct packet 3 1 i j = true := by decide +kernel
theorem chk_product3_2 : ∀ i j, checkProduct packet 3 2 i j = true := by decide +kernel
theorem chk_product3_3 : ∀ i j, checkProduct packet 3 3 i j = true := by decide +kernel
theorem chk_product3_4 : ∀ i j, checkProduct packet 3 4 i j = true := by decide +kernel
theorem chk_product3_5 : ∀ i j, checkProduct packet 3 5 i j = true := by decide +kernel
theorem chk_product3_6 : ∀ i j, checkProduct packet 3 6 i j = true := by decide +kernel


end RKResearch.Certified.ERK10Q3TowerData
