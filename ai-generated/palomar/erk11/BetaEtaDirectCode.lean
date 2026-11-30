
module

public import BetaEtaGuards

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh Donor
set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem etaXExactGraph : divR arRef (some 687) (some 3840)=some 4135 := by decide +kernel
theorem etaYExactGraph : divR arRef (some 3985) (some 4936)=some 5293 := by decide +kernel
theorem etaActualXId : etaIds[0]! =4135 := by decide +kernel
theorem etaActualYId : etaIds[1]! =5293 := by decide +kernel
theorem etaOldXDonorRead : (shiftIds[1]!)[13]! =687 := by decide +kernel
#print axioms etaXExactGraph
end ERKPhysical.BetaTables

