module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_1_0 : cardRefs 1 0=cRefs 1 0 := by decide +kernel
theorem cardAt_1_0 : ev arRef (some (bankNodeIds[1]!)[0]!) (cRefs 1 0)=some (dID 1 0) :=
  by decide +kernel
#print axioms cardPoly_1_0
#print axioms cardAt_1_0

end ERKPhysical.BetaTables
