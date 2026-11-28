module

public import RKCert.ReviewedNative.ERK10Q3TowerData

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxSynthPendingDepth 100000
theorem chk_A2 : ∀ i, checkA packet 2 i = true := by decide +kernel
theorem chk_C2 : ∀ i, checkC packet 2 i = true := by decide +kernel
theorem chk_primitive2 : checkPrimitive packet 2 = true := by decide +kernel
theorem chk_silent2 : ∀ i, checkSilent packet 2 i = true := by decide +kernel
theorem chk_product2_0 : ∀ i j, checkProduct packet 2 0 i j = true := by decide +kernel
theorem chk_product2_1 : ∀ i j, checkProduct packet 2 1 i j = true := by decide +kernel
theorem chk_product2_2 : ∀ i j, checkProduct packet 2 2 i j = true := by decide +kernel
theorem chk_product2_3 : ∀ i j, checkProduct packet 2 3 i j = true := by decide +kernel
theorem chk_product2_4 : ∀ i j, checkProduct packet 2 4 i j = true := by decide +kernel
theorem chk_product2_5 : ∀ i j, checkProduct packet 2 5 i j = true := by decide +kernel
theorem chk_product2_6 : ∀ i j, checkProduct packet 2 6 i j = true := by decide +kernel
theorem chk_product2_7 : ∀ i j, checkProduct packet 2 7 i j = true := by decide +kernel


end RKResearch.Certified.ERK10Q3TowerData
