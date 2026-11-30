module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_1_6 : cardRefs 1 6=cRefs 1 6 := by decide +kernel
theorem cardAt_1_6 : ev arRef (some (bankNodeIds[1]!)[6]!) (cRefs 1 6)=some (dID 1 6) :=
  by decide +kernel
#print axioms cardPoly_1_6
#print axioms cardAt_1_6

end ERKPhysical.BetaTables
