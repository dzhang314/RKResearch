module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_2_1 : cardRefs 2 1=cRefs 2 1 := by decide +kernel
theorem cardAt_2_1 : ev arRef (some (bankNodeIds[2]!)[1]!) (cRefs 2 1)=some (dID 2 1) :=
  by decide +kernel
#print axioms cardPoly_2_1
#print axioms cardAt_2_1

end ERKPhysical.BetaTables
