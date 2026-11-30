module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_1_8 : cardRefs 1 8=cRefs 1 8 := by decide +kernel
theorem cardAt_1_8 : ev arRef (some (bankNodeIds[1]!)[8]!) (cRefs 1 8)=some (dID 1 8) :=
  by decide +kernel
#print axioms cardPoly_1_8
#print axioms cardAt_1_8

end ERKPhysical.BetaTables
