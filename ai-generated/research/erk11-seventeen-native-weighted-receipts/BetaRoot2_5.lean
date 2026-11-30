module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_2_5 : cardRefs 2 5=cRefs 2 5 := by decide +kernel
theorem cardAt_2_5 : ev arRef (some (bankNodeIds[2]!)[5]!) (cRefs 2 5)=some (dID 2 5) :=
  by decide +kernel
#print axioms cardPoly_2_5
#print axioms cardAt_2_5

end ERKPhysical.BetaTables
