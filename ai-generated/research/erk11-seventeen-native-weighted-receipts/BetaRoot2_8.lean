module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_2_8 : cardRefs 2 8=cRefs 2 8 := by decide +kernel
theorem cardAt_2_8 : ev arRef (some (bankNodeIds[2]!)[8]!) (cRefs 2 8)=some (dID 2 8) :=
  by decide +kernel
#print axioms cardPoly_2_8
#print axioms cardAt_2_8

end ERKPhysical.BetaTables
