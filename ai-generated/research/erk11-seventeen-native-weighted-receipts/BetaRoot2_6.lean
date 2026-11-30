module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_2_6 : cardRefs 2 6=cRefs 2 6 := by decide +kernel
theorem cardAt_2_6 : ev arRef (some (bankNodeIds[2]!)[6]!) (cRefs 2 6)=some (dID 2 6) :=
  by decide +kernel
#print axioms cardPoly_2_6
#print axioms cardAt_2_6

end ERKPhysical.BetaTables
