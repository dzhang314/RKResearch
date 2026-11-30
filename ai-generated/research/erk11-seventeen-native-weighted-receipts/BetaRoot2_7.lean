module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_2_7 : cardRefs 2 7=cRefs 2 7 := by decide +kernel
theorem cardAt_2_7 : ev arRef (some (bankNodeIds[2]!)[7]!) (cRefs 2 7)=some (dID 2 7) :=
  by decide +kernel
#print axioms cardPoly_2_7
#print axioms cardAt_2_7

end ERKPhysical.BetaTables
