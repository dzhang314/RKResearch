module

public import BetaReceiptData

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh
set_option maxRecDepth 125000
set_option maxHeartbeats 0


theorem cardPoly_0_6 : cardRefs 0 6=cRefs 0 6 := by decide +kernel
theorem cardAt_0_6 : ev arRef (some (bankNodeIds[0]!)[6]!) (cRefs 0 6)=some (dID 0 6) :=
  by decide +kernel
#print axioms cardPoly_0_6
#print axioms cardAt_0_6

end ERKPhysical.BetaTables
