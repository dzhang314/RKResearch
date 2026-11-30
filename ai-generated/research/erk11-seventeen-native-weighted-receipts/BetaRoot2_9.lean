module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_2_9 : cardRefs 2 9=cRefs 2 9 := by decide +kernel
theorem cardAt_2_9 : ev arRef (some (bankNodeIds[2]!)[9]!) (cRefs 2 9)=some (dID 2 9) :=
  by decide +kernel
#print axioms cardPoly_2_9
#print axioms cardAt_2_9

end ERKPhysical.BetaTables
