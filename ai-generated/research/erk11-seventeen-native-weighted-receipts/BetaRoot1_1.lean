module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_1_1 : cardRefs 1 1=cRefs 1 1 := by decide +kernel
theorem cardAt_1_1 : ev arRef (some (bankNodeIds[1]!)[1]!) (cRefs 1 1)=some (dID 1 1) :=
  by decide +kernel
#print axioms cardPoly_1_1
#print axioms cardAt_1_1

end ERKPhysical.BetaTables
