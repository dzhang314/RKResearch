module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_1_7 : cardRefs 1 7=cRefs 1 7 := by decide +kernel
theorem cardAt_1_7 : ev arRef (some (bankNodeIds[1]!)[7]!) (cRefs 1 7)=some (dID 1 7) :=
  by decide +kernel
#print axioms cardPoly_1_7
#print axioms cardAt_1_7

end ERKPhysical.BetaTables
