module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_0_5 : cardRefs 0 5=cRefs 0 5 := by decide +kernel
theorem cardAt_0_5 : ev arRef (some (bankNodeIds[0]!)[5]!) (cRefs 0 5)=some (dID 0 5) :=
  by decide +kernel
#print axioms cardPoly_0_5
#print axioms cardAt_0_5

end ERKPhysical.BetaTables
