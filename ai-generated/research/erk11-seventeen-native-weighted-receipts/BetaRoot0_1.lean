module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_0_1 : cardRefs 0 1=cRefs 0 1 := by decide +kernel
theorem cardAt_0_1 : ev arRef (some (bankNodeIds[0]!)[1]!) (cRefs 0 1)=some (dID 0 1) :=
  by decide +kernel
#print axioms cardPoly_0_1
#print axioms cardAt_0_1

end ERKPhysical.BetaTables
