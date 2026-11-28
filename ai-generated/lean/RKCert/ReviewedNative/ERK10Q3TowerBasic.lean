module

public import RKCert.ReviewedNative.ERK10Q3TowerData

@[expose] public section

namespace RKResearch.Certified.ERK10Q3TowerData
open ERK10Q3TowerFlagReplay CubicQuadraticQuadraticReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxSynthPendingDepth 100000
theorem chk_node : checkNode packet = true := by decide +kernel
theorem chk_bush : checkBush packet = true := by decide +kernel
theorem chk_scalar0 : checkScalar packet 0 = true := by decide +kernel
theorem chk_scalar1 : checkScalar packet 1 = true := by decide +kernel
theorem chk_scalar2 : checkScalar packet 2 = true := by decide +kernel
theorem chk_scalar3 : checkScalar packet 3 = true := by decide +kernel
theorem chk_scalar4 : checkScalar packet 4 = true := by decide +kernel
theorem chk_scalar5 : checkScalar packet 5 = true := by decide +kernel
theorem chk_scalar6 : checkScalar packet 6 = true := by decide +kernel
theorem chk_scalar7 : checkScalar packet 7 = true := by decide +kernel
theorem chk_scalar8 : checkScalar packet 8 = true := by decide +kernel
theorem chk_scalar9 : checkScalar packet 9 = true := by decide +kernel


end RKResearch.Certified.ERK10Q3TowerData
