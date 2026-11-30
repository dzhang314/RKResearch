module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_1_5 : cardRefs 1 5=cRefs 1 5 := by decide +kernel
theorem cardAt_1_5 : ev arRef (some (bankNodeIds[1]!)[5]!) (cRefs 1 5)=some (dID 1 5) :=
  by decide +kernel
#print axioms cardPoly_1_5
#print axioms cardAt_1_5

end ERKPhysical.BetaTables
