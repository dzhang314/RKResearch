module

public import RKCert.ReviewedNative.ERK10Q3TowerData

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxSynthPendingDepth 100000
theorem chk_A0 : ∀ i, checkA packet 0 i = true := by decide +kernel
theorem chk_C0 : ∀ i, checkC packet 0 i = true := by decide +kernel
theorem chk_primitive0 : checkPrimitive packet 0 = true := by decide +kernel
theorem chk_silent0 : ∀ i, checkSilent packet 0 i = true := by decide +kernel
theorem chk_product0_0 : ∀ i j, checkProduct packet 0 0 i j = true := by decide +kernel
theorem chk_product0_1 : ∀ i j, checkProduct packet 0 1 i j = true := by decide +kernel
theorem chk_product0_2 : ∀ i j, checkProduct packet 0 2 i j = true := by decide +kernel
theorem chk_product0_3 : ∀ i j, checkProduct packet 0 3 i j = true := by decide +kernel
theorem chk_product0_4 : ∀ i j, checkProduct packet 0 4 i j = true := by decide +kernel
theorem chk_product0_5 : ∀ i j, checkProduct packet 0 5 i j = true := by decide +kernel
theorem chk_product0_6 : ∀ i j, checkProduct packet 0 6 i j = true := by decide +kernel
theorem chk_product0_7 : ∀ i j, checkProduct packet 0 7 i j = true := by decide +kernel
theorem chk_product0_8 : ∀ i j, checkProduct packet 0 8 i j = true := by decide +kernel
theorem chk_product0_9 : ∀ i j, checkProduct packet 0 9 i j = true := by decide +kernel


end RKResearch.Certified.ERK10Q3TowerData
