module

public import RKCert.ReviewedNative.ERK10Q3TowerData

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxSynthPendingDepth 100000
theorem chk_A1 : ∀ i, checkA packet 1 i = true := by decide +kernel
theorem chk_C1 : ∀ i, checkC packet 1 i = true := by decide +kernel
theorem chk_primitive1 : checkPrimitive packet 1 = true := by decide +kernel
theorem chk_silent1 : ∀ i, checkSilent packet 1 i = true := by decide +kernel
theorem chk_product1_0 : ∀ i j, checkProduct packet 1 0 i j = true := by decide +kernel
theorem chk_product1_1 : ∀ i j, checkProduct packet 1 1 i j = true := by decide +kernel
theorem chk_product1_2 : ∀ i j, checkProduct packet 1 2 i j = true := by decide +kernel
theorem chk_product1_3 : ∀ i j, checkProduct packet 1 3 i j = true := by decide +kernel
theorem chk_product1_4 : ∀ i j, checkProduct packet 1 4 i j = true := by decide +kernel
theorem chk_product1_5 : ∀ i j, checkProduct packet 1 5 i j = true := by decide +kernel
theorem chk_product1_6 : ∀ i j, checkProduct packet 1 6 i j = true := by decide +kernel
theorem chk_product1_7 : ∀ i j, checkProduct packet 1 7 i j = true := by decide +kernel
theorem chk_product1_8 : ∀ i j, checkProduct packet 1 8 i j = true := by decide +kernel


end RKResearch.Certified.ERK10Q3TowerData
