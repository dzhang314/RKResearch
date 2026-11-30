module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_1_3 : cardRefs 1 3=cRefs 1 3 := by decide +kernel
theorem cardAt_1_3 : ev arRef (some (bankNodeIds[1]!)[3]!) (cRefs 1 3)=some (dID 1 3) :=
  by decide +kernel
#print axioms cardPoly_1_3
#print axioms cardAt_1_3

end ERKPhysical.BetaTables
