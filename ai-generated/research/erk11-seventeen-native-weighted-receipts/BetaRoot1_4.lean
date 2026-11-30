module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_1_4 : cardRefs 1 4=cRefs 1 4 := by decide +kernel
theorem cardAt_1_4 : ev arRef (some (bankNodeIds[1]!)[4]!) (cRefs 1 4)=some (dID 1 4) :=
  by decide +kernel
#print axioms cardPoly_1_4
#print axioms cardAt_1_4

end ERKPhysical.BetaTables
