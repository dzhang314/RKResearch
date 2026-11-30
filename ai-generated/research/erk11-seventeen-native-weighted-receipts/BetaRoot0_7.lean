module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_0_7 : cardRefs 0 7=cRefs 0 7 := by decide +kernel
theorem cardAt_0_7 : ev arRef (some (bankNodeIds[0]!)[7]!) (cRefs 0 7)=some (dID 0 7) :=
  by decide +kernel
#print axioms cardPoly_0_7
#print axioms cardAt_0_7

end ERKPhysical.BetaTables
