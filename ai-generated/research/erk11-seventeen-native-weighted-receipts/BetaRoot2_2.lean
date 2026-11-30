module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_2_2 : cardRefs 2 2=cRefs 2 2 := by decide +kernel
theorem cardAt_2_2 : ev arRef (some (bankNodeIds[2]!)[2]!) (cRefs 2 2)=some (dID 2 2) :=
  by decide +kernel
#print axioms cardPoly_2_2
#print axioms cardAt_2_2

end ERKPhysical.BetaTables
