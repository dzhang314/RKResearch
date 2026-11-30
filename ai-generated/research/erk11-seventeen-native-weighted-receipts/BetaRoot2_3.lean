module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_2_3 : cardRefs 2 3=cRefs 2 3 := by decide +kernel
theorem cardAt_2_3 : ev arRef (some (bankNodeIds[2]!)[3]!) (cRefs 2 3)=some (dID 2 3) :=
  by decide +kernel
#print axioms cardPoly_2_3
#print axioms cardAt_2_3

end ERKPhysical.BetaTables
